// Independent forward checker for DIMACS and binary positive-hint CaDiCaL LRAT.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

static void need(bool b, const char* message) {
    if (!b) throw std::runtime_error(message);
}

static int number(FILE* f) {
    uint64_t value = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        int byte = std::getc(f);
        need(byte != EOF, "truncated LRAT integer");
        value |= uint64_t(byte & 127) << shift;
        if (byte < 128) {
            need(value != 1 && value <= UINT32_MAX, "invalid signed LRAT integer");
            int magnitude = int(value >> 1);
            return (value & 1) ? -magnitude : magnitude;
        }
    }
    throw std::runtime_error("oversized LRAT integer");
}

int main(int argc, char** argv) {
    try {
        need(argc == 3, "usage: lrat_rup problem.cnf proof.lrat");
        std::ifstream in(argv[1]);
        std::string p, cnf;
        int vars, count;
        need(bool(in >> p >> cnf >> vars >> count) && p == "p" && cnf == "cnf"
             && vars > 0 && count >= 0, "invalid DIMACS header");
        using Clause = std::vector<int>;
        // A null pointer denotes a deleted or absent clause, distinct from an empty one.
        std::vector<std::unique_ptr<Clause>> db(1);
        bool empty = false;
        auto validLiteral = [vars](int x) { return x >= -vars && x <= vars && x != 0; };
        for (int i = 0; i < count; ++i) {
            std::unique_ptr<Clause> c(new Clause);
            for (;;) {
                int x;
                need(bool(in >> x), "invalid DIMACS literal");
                if (x == 0) break;
                need(validLiteral(x), "DIMACS literal out of range");
                c->push_back(x);
            }
            empty |= c->empty();
            db.push_back(std::move(c));
        }
        std::string extra;
        need(!(in >> extra), "extra DIMACS clauses");
        std::unique_ptr<FILE, decltype(&std::fclose)> proof(std::fopen(argv[2], "rb"), &std::fclose);
        need(bool(proof), "cannot open LRAT");
        FILE* f = proof.get();
        size_t steps = 0;
        std::vector<uint32_t> marked(size_t(vars) * 2 + 1);
        for (int op; (op = std::getc(f)) != EOF; ) {
            if (op == 'd') {
                for (int h; (h = number(f)) != 0; ) {
                    need(h > 0 && size_t(h) < db.size() && db[h], "invalid deletion");
                    db[h].reset();
                }
                continue;
            }
            need(op == 'a', "invalid opcode");
            int id = number(f);
            need(id > 0 && size_t(id) == db.size(), "expected contiguous increasing clause ID");
            std::unique_ptr<Clause> c(new Clause);
            for (int x; (x = number(f)) != 0; ) {
                need(validLiteral(x), "invalid LRAT literal");
                c->push_back(x);
                marked[vars - x] = id;
            }
            bool conflict = false;
            for (int h; (h = number(f)) != 0; ) {
                need(h > 0 && size_t(h) < db.size() && db[h] && !conflict, "invalid RUP hint");
                int unit = 0;
                for (int x : *db[h]) {
                    need(marked[vars+x] != uint32_t(id), "satisfied RUP antecedent");
                    if (marked[vars-x] != uint32_t(id)) {
                        need(unit == 0, "non-unit RUP antecedent");
                        unit = x;
                    }
                }
                if (unit == 0) conflict = true;
                else marked[vars + unit] = id;
            }
            need(conflict, "missing RUP contradiction");
            empty |= c->empty();
            db.push_back(std::move(c));
            ++steps;
        }
        need(!std::ferror(f) && empty, "no empty clause or input error");
        std::cout << "binary LRAT checked; input clauses " << count
                  << ", RUP steps " << steps << ", empty clause verified\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n'; return 1;
    }
}
