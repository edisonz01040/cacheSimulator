/*
CS-UY 2214
Adapted from Jeff Epstein
Starter code for E20 cache Simulator
simcache.cpp
*/

#include <cstddef>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
#include <limits>
#include <iomanip>
#include <regex>
#include <cstdlib>

using namespace std;

// Some helpful constant values that we'll be using.
size_t const static NUM_REGS = 8;
size_t const static MEM_SIZE = 1<<13;
size_t const static REG_SIZE = 1<<16;

/*
    Loads an E20 machine code file into the list
    provided by mem. We assume that mem is
    large enough to hold the values in the machine
    code file.

    @param f Open file to read from
    @param mem Array represetnting memory into which to read program
*/
void load_machine_code(ifstream &f, unsigned mem[]) {
    regex machine_code_re("^ram\\[(\\d+)\\] = 16'b(\\d+);.*$");
    size_t expectedaddr = 0;
    string line;
    while (getline(f, line)) {
        smatch sm;
        if (!regex_match(line, sm, machine_code_re)) {
            cerr << "Can't parse line: " << line << endl;
            exit(1);
        }
        size_t addr = stoi(sm[1], nullptr, 10);
        unsigned instr = stoi(sm[2], nullptr, 2);
        if (addr != expectedaddr) {
            cerr << "Memory addresses encountered out of sequence: " << addr << endl;
            exit(1);
        }
        if (addr >= MEM_SIZE) {
            cerr << "Program too big for memory" << endl;
            exit(1);
        }
        expectedaddr ++;
        mem[addr] = instr;
    }
}

/*increments the pc by 1 and wraps it to 16 bits, preventing overflow*/
unsigned incrementPC(unsigned programCounter) {
    return ((REG_SIZE - 1) & (programCounter + 1));
    /*everytime PC is incremented, check if PC overflows 16 bits*/
}

/*fills the rest of the number with the msb*/
unsigned signExtend7Bit(unsigned imm) {
    if (imm & 64) {
        /*if the sign bit is set then fill top 9 bits with 1s*/
        return ((REG_SIZE - 1) & (imm | 0xFF80));
    }
    return imm;
}

/*
    Prints out the correctly-formatted configuration of a cache.

    @param cache_name The name of the cache. "L1" or "L2"

    @param size The total size of the cache, measured in memory cells.
        Excludes metadata

    @param assoc The associativity of the cache. One of [1,2,4,8,16]

    @param blocksize The blocksize of the cache. One of [1,2,4,8,16,32,64])

    @param num_rows The number of rows in the given cache.
*/
void print_cache_config(const string &cache_name, int size, int assoc, int blocksize, int num_rows) {
    cout << "Cache " << cache_name << " has size " << size <<
        ", associativity " << assoc << ", blocksize " << blocksize <<
        ", rows " << num_rows << endl;
}

/*
    Prints out a correctly-formatted log entry.

    @param cache_name The name of the cache where the event
        occurred. "L1" or "L2"

    @param status The kind of cache event. "SW", "HIT", or
        "MISS"

    @param pc The program counter of the memory
        access instruction

    @param addr The memory address being simulateAccessed.

    @param index The cache index or set number where the data
        is stored.
*/
void print_log_entry(const string &cache_name, const string &status, int pc, int addr, int index) {
    cout << left << setw(8) << cache_name + " " + status <<  right <<
        " pc:" << setw(5) << pc <<
        "\taddr:" << setw(5) << addr <<
        "\trow:" << setw(4) << index << endl;
}

struct Cache {
    string name;
    int size;
    int assoc;
    int blocksize;
    int num_rows;
    vector<vector<unsigned>> rows;
    /*initialize member variables*/

    /*default constructor*/
    Cache(const string &cache_name, int cache_size, int cache_assoc, int cache_blockSize) : name(cache_name), 
    size(cache_size), assoc(cache_assoc), blocksize(cache_blockSize), num_rows(cache_size / (cache_assoc * cache_blockSize)),
    rows(num_rows) {
        print_cache_config(name, size, assoc, blocksize, num_rows);
        /*everytime a cache is constructed, print the name, size, associativity, block size, and the number of rows*/
    }

    /*simultes a read or write on the cache by using
    a lru replacement and write allocate policy*/
    bool access(unsigned addr, unsigned pc, bool write) {
        unsigned block = addr / (blocksize);
        int index = (block % (num_rows));
        unsigned tag = block / (num_rows);        
        bool hit = false;

        for (size_t i = 0; i < rows[index].size(); i++) {
            /*search for tag in the row*/
            if (rows[index][i] == tag) {
                /*if tag found then hit*/
                hit = true;
                rows[index].erase(rows[index].begin() + i);
                rows[index].push_back(tag);
                /*erase the tag and reinsert at back of queue*/
                break;
            }
        }

        if (!hit) {
            /*if miss*/
            if (int(rows[index].size()) == assoc) {
                /*if row is full, evict lru*/
                rows[index].erase(rows[index].begin());
            }
            /*add tag*/
            rows[index].push_back(tag);
        }

        string status;

        if (write) {print_log_entry(name, "SW", int(pc), int(addr), index);}
        else if (hit) {print_log_entry(name, "HIT", int(pc), int(addr), index);}
        else {{print_log_entry(name, "MISS", int(pc), int(addr), index);}}
        /*print result*/
        
        return hit;
    }
};

/*parses the machine instruction by updating related registers, program counter, and caches*/
void parseInstruction(unsigned instruction, unsigned &programCounter, unsigned generalPurposeRegisters[], unsigned memoryStack[], vector<Cache> &caches) {
    unsigned opcode{instruction >> 13};

    if (opcode == 0) { /*3 register instructions*/
        unsigned regOne{(instruction >> 10) & 7};
        unsigned regTwo{(instruction >> 7) & 7};
        unsigned regThree{(instruction >> 4) & 7};
        unsigned immediateValue{(instruction) & 15};

        if (immediateValue == 8) {
            /*jr instruction*/
            programCounter = generalPurposeRegisters[regOne];
            return;
        }

        if (regThree == 0) {
            /*if register to be modified is the zero
            register, increment PC and ignore instruction*/
            programCounter = incrementPC(programCounter);
            return;
        }

        if (immediateValue == 0) {
            /*add instruction*/
            generalPurposeRegisters[regThree] = ((REG_SIZE - 1) & (generalPurposeRegisters[regOne] + generalPurposeRegisters[regTwo]));
        } 
        
        else if (immediateValue == 1) {
            /*sub instruction*/
            generalPurposeRegisters[regThree] = ((REG_SIZE - 1) & (generalPurposeRegisters[regOne] - generalPurposeRegisters[regTwo]));
        } 
        
        else if (immediateValue == 2) {
            /*or instruction*/
            generalPurposeRegisters[regThree] = (generalPurposeRegisters[regOne] | generalPurposeRegisters[regTwo]);
        } 
        
        else if (immediateValue == 3) {
            /*and instruction*/
            generalPurposeRegisters[regThree] = (generalPurposeRegisters[regOne] & generalPurposeRegisters[regTwo]);
        } 
        
        else if (immediateValue == 4) {
            /*set less than instruction*/
            if (generalPurposeRegisters[regOne] < generalPurposeRegisters[regTwo]) {
                /*if the val in regA is less than the val in regB*/
                generalPurposeRegisters[regThree] = 1;
            }

            else {
                /*if not*/
                generalPurposeRegisters[regThree] = 0;
            }
        }

        programCounter = incrementPC(programCounter);
    }

    else if (opcode == 2 || opcode == 3) { /*no register instructions (j and jal)*/
        unsigned immediateValue{(instruction) & 8191};

        if (opcode == 2) {
            /*j instruction*/
            programCounter = immediateValue;
        }

        else if (opcode == 3) {
            /*jal instruction*/
            generalPurposeRegisters[7] = incrementPC(programCounter);
            programCounter = immediateValue;
        }
    }

    else { /*2 register instructions*/
        unsigned regOne{(instruction >> 10) & 7};
        unsigned regTwo{(instruction >> 7) & 7};
        unsigned immediateValue{(instruction) & 127};
        unsigned signExtendedImm{signExtend7Bit(immediateValue)};

        if (opcode == 1) {
            /*addi instruction*/
            if (regTwo != 0) {
                generalPurposeRegisters[regTwo] = ((REG_SIZE - 1) & (generalPurposeRegisters[regOne] + signExtendedImm));
            }

            programCounter = incrementPC(programCounter);
        }

        else if (opcode == 4) {
            /*lw instruction*/
            unsigned memAddress = (MEM_SIZE - 1) & (generalPurposeRegisters[regOne] + signExtendedImm);

            if (!caches.empty()) {
                bool l1_hit = caches[0].access(memAddress, programCounter, false);
                /*if cache is empty, access l1 first
                */
                if (!l1_hit && caches.size() > 1) {
                    caches[1].access(memAddress, programCounter, false);
                    /*access l2 if it exists and l1 is a miss*/
                }
            }
            
            if (regTwo != 0) {
                generalPurposeRegisters[regTwo] = memoryStack[memAddress];
            }

            programCounter = incrementPC(programCounter);
        }

        else if (opcode == 5) {
            /*sw instruction*/
            unsigned memAddress = (MEM_SIZE - 1) & (generalPurposeRegisters[regOne] + signExtendedImm);

            for (size_t i = 0; i < caches.size(); i++) {
                caches[i].access(memAddress, programCounter, true);
            }
            //update all existing configured caches
            //set write to true so the access is logged as a sw and updates the block in each cache

            memoryStack[memAddress] = generalPurposeRegisters[regTwo];
            programCounter = incrementPC(programCounter);
        }

        else if (opcode == 6) {
            /*jeq instruction*/
            if (generalPurposeRegisters[regOne] == generalPurposeRegisters[regTwo]) {
                programCounter = ((REG_SIZE - 1) & (programCounter + 1 + signExtendedImm));
            }

            else {
                programCounter = incrementPC(programCounter);
            }
        }

        else if (opcode == 7) {
            /*slti instruction*/
            if (regTwo != 0) {
                if (generalPurposeRegisters[regOne] < signExtendedImm) {
                    generalPurposeRegisters[regTwo] = 1;
                }

                else {
                    generalPurposeRegisters[regTwo] = 0;
                }
            }

            programCounter = incrementPC(programCounter);
        }
    }
}

/**
    Main function
    Takes command-line args as documented below
*/


int main(int argc, char *argv[]) {
    /*
        Parse the command-line arguments
    */
    char *filename = nullptr;
    bool do_help = false;
    bool arg_error = false;
    string cache_config;
    for (int i=1; i<argc; i++) {
        string arg(argv[i]);
        if (arg.rfind("-",0)==0) {
            if (arg== "-h" || arg == "--help")
                do_help = true;
            else if (arg=="--cache") {
                i++;
                if (i>=argc)
                    arg_error = true;
                else
                    cache_config = argv[i];
            }
            else
                arg_error = true;
        } else {
            if (filename == nullptr)
                filename = argv[i];
            else
                arg_error = true;
        }
    }
    /* Display error message if appropriate */
    if (arg_error || do_help || filename == nullptr) {
        cerr << "usage " << argv[0] << " [-h] [--cache CACHE] filename" << endl << endl;
        cerr << "Simulate E20 cache" << endl << endl;
        cerr << "positional arguments:" << endl;
        cerr << "  filename    The file containing machine code, typically with .bin suffix" << endl<<endl;
        cerr << "optional arguments:"<<endl;
        cerr << "  -h, --help  show this help message and exit"<<endl;
        cerr << "  --cache CACHE  Cache configuration: size,associativity,blocksize (for one"<<endl;
        cerr << "                 cache) or"<<endl;
        cerr << "                 size,associativity,blocksize,size,associativity,blocksize"<<endl;
        cerr << "                 (for two caches)"<<endl;
        return 1;
    }

    ifstream f(filename);
    if (!f.is_open()) {
        cerr << "Can't open file "<<filename<<endl;
        return 1;
    }
    // TODO: your code here. Load f and parse using load_machine_code

    unsigned memoryStack[MEM_SIZE]{0};
    load_machine_code(f, memoryStack);

    // TODO: your code here. Do simulation.

    vector<Cache> caches;
    unsigned programCounter{0};
    unsigned generalPurposeRegisters[NUM_REGS]{0};

    bool halt = false;

    /* parse cache config */
    if (cache_config.size() > 0) {
        vector<int> parts;
        size_t pos;
        size_t lastpos = 0;
        while ((pos = cache_config.find(",", lastpos)) != string::npos) {
            parts.push_back(stoi(cache_config.substr(lastpos,pos)));
            lastpos = pos + 1;
        }
        parts.push_back(stoi(cache_config.substr(lastpos)));
        if (parts.size() == 3) {
            int L1size = parts[0];
            int L1assoc = parts[1];
            int L1blockSize = parts[2];
            // TODO: execute E20 program and simulate one cache here

            caches.push_back(Cache("L1", L1size, L1assoc, L1blockSize));
            /*create an l1 cache for simulation in the vector*/

        } else if (parts.size() == 6) {
            int L1size = parts[0];
            int L1assoc = parts[1];
            int L1blockSize = parts[2];
            int L2size = parts[3];
            int L2assoc = parts[4];
            int L2blockSize = parts[5];
            // TODO: execute E20 program and simulate two caches here

            caches.push_back(Cache("L1", L1size, L1assoc, L1blockSize));
            caches.push_back(Cache("L2", L2size, L2assoc, L2blockSize));
            /*create an l1 and l2 caches for simulation in the vector*/
            
        } else {
            cerr << "Invalid cache config"  << endl;
            return 1;
        }
    }

    while (!halt) {
        unsigned previousPC{programCounter};
        unsigned instruction{(memoryStack[programCounter & (MEM_SIZE - 1)])};

        parseInstruction(instruction, programCounter, generalPurposeRegisters, memoryStack, caches);

        if (programCounter == previousPC) {
            halt = true;
        }
    }

    return 0;
}
//ra0Eequ6ucie6Jei0koh6phishohm9