// Remove unused RUP derivations from a binary, positive-hint LRAT refutation.
// The resulting trace is rechecked by the original independent checker.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <vector>

using Bytes = std::vector<unsigned char>;

static unsigned get(const Bytes &data, size_t &i) {
    unsigned value = 0;
    for (int shift=0; shift<=28 && i<data.size(); shift+=7) {
        unsigned c=data[i++];
        value |= (c&127)<<shift;
        if (c<128) return value;
    }
    throw std::runtime_error("truncated varint");
}

static void put(std::ostream &out, unsigned n) {
    while (n>=128) { out.put(static_cast<char>((n&127)|128)); n>>=7; }
    out.put(static_cast<char>(n));
}

int main(int argc, char **argv) {
    if (argc!=3) return 1;
    std::ifstream in(argv[1],std::ios::binary);
    Bytes data((std::istreambuf_iterator<char>(in)),{});
    std::vector<size_t> offsets;
    size_t i=0, empty=0;
    unsigned base=0;
    while (i<data.size()) {
        size_t start=i;
        unsigned op=data[i++];
        if (op=='d') { while (get(data,i)); continue; }
        if (op!='a') throw std::runtime_error("unknown LRAT operation");
        unsigned id=get(data,i)/2;
        if (offsets.empty()) base=id;
        if (id!=base+offsets.size()) throw std::runtime_error("unexpected ID");
        offsets.push_back(start);
        if (data.at(i)==0) empty=offsets.size();
        while (get(data,i)); while (get(data,i));
    }
    if (!empty) throw std::runtime_error("missing empty clause");
    std::vector<unsigned> used(offsets.size(),0);
    used[empty-1]=1;
    for (size_t n=empty; n>0; --n) {
        if (!used[n-1]) continue;
        size_t p=offsets[n-1]+1;
        get(data,p); while (get(data,p));
        for (unsigned v; (v=get(data,p)); ) {
            if (v&1) throw std::runtime_error("RAT hint");
            unsigned id=v/2;
            if (id>=base) used.at(id-base)=1;
        }
    }
    unsigned next=base;
    std::ofstream out(argv[2],std::ios::binary);
    for (size_t n=0; n<empty; ++n) {
        if (!used[n]) continue;
        used[n]=next++;
        size_t p=offsets[n]+1;
        get(data,p);
        out.put('a'); put(out,2*used[n]);
        unsigned v;
        while ((v=get(data,p))) put(out,v);
        put(out,0);
        while ((v=get(data,p))) {
            unsigned id=v/2;
            put(out,2*(id<base?id:used.at(id-base)));
        }
        put(out,0);
    }
    if (!out) throw std::runtime_error("cannot write trace");
}
