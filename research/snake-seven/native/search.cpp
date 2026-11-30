#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned __int128;
using U64 = uint64_t;
int dim=7, target=51, cut=10, rank_filter=-1, stop_depth=51;
int n, rank_end=-1;
bool use_strong_bounds=true;
Mask universe, even_vertices;
std::array<Mask,128> neighbors{};
std::array<Mask,7> lower_half{};
std::array<std::array<Mask,7>,7> transpose_bits{};
std::array<uint8_t,65536> forest_max{};
std::array<int,64> path{};
std::array<U64,65> calls{}, passed{}, clipped{};
U64 forest_closes=0, component_closes=0, found=0;
int rank_total=0;

Mask bit(int i) {return Mask(1)<<i;}
int size(Mask x) {return __builtin_popcountll(U64(x))+__builtin_popcountll(U64(x>>64));}
int first(Mask x) {assert(x);return U64(x) ? __builtin_ctzll(U64(x)) : 64+__builtin_ctzll(U64(x>>64));}

void init() {
    n=1<<dim; universe= dim==7 ? ~Mask(0) : bit(n)-1;
    for(int v=0;v<n;++v){
        if(!(__builtin_popcount(unsigned(v))&1)) even_vertices|=bit(v);
        for(int i=0;i<dim;++i){
            neighbors[v]|=bit(v^(1<<i));
            if(!(v&(1<<i))) lower_half[i]|=bit(v);
            for(int j=i+1;j<dim;++j)
                if((v&(1<<i)) && !(v&(1<<j))) transpose_bits[i][j]|=bit(v);
        }
    }
    // Each included vertex has degree at most two, and a linear forest has
    // exactly |V|-|components| edges. Take the downset maximum by one-bit deletions.
    for(int m=1;m<65536;++m) {
        int edge_twice=0; bool valid=true;
        for(int v=0;v<16;++v) if(m>>v&1) {
            int adj=int(neighbors[v]&0xffff)&m;
            int deg=__builtin_popcount(unsigned(adj));
            edge_twice+=deg;
            if(deg>2) {valid=false;break;}
        }
        if(valid){
            int rem=m,components=0;
            while(rem) {
                ++components; int fringe=rem&-rem;rem^=fringe;
                while(fringe) {
                    int f=fringe&-fringe;fringe-=f;
                    int v=__builtin_ctz(unsigned(f));
                    int next=int(neighbors[v]&0xffff)&rem;
                    rem^=next;fringe|=next;
                }
            }
            valid=(edge_twice/2==__builtin_popcount(unsigned(m))-components);
        }
        if(valid) forest_max[m]=__builtin_popcount(unsigned(m));
        else for(int rem=m;rem;rem&=rem-1)
            forest_max[m]=std::max(forest_max[m],forest_max[m^(rem&-rem)]);
    }
}
Mask transpose(Mask x,int i,int j){
    assert(i<j);int d=(1<<j)-(1<<i);
    Mask delta=((x>>d)^x)&transpose_bits[i][j];return x^delta^(delta<<d);
}
int forest_bound(Mask x) {
    int total=0;
    for(int i=0;i<n/16;++i){total+=forest_max[uint16_t(x)];x>>=16;}
    return total;
}
Mask adjacent(Mask x){
    Mask y=0;
    for(int i=0;i<dim;++i)y|=((x&lower_half[i])<<(1<<i))|((x&~lower_half[i])>>(1<<i));
    return y;
}
void solve(int depth,int used,int v,Mask banned,int rank) {
    if(depth==cut) {rank=rank_total++; if(rank_filter>=0 && (rank<rank_filter || rank>=rank_end))return;}
    ++calls[depth];path[depth]=v;
    if(depth==target){++found;return;}
    // Every vertex after the next one avoids the current endpoint's closed neighborhood.
    Mask next_ban=banned|neighbors[v]|bit(v);
    Mask free=universe&~next_ban;
    const int needed=target-depth-1;
    if(size(free)<needed)return;
    if(use_strong_bounds && depth>=cut) {
        if(forest_bound(free)<needed){++forest_closes;return;}
        if(dim>=6 && forest_bound(transpose(transpose(free,0,4),1,5))<needed){++forest_closes;return;}
        if(dim==7 && forest_bound(transpose(transpose(free,2,5),3,6))<needed){++forest_closes;return;}
    }
    ++passed[depth];
    if(depth==stop_depth){++clipped[depth];return;}
    int limit=std::min(dim,used+1);
    for(int i=0;i<limit;++i) {
        int w=v^(1<<i);if(banned&bit(w))continue;
        if(use_strong_bounds && depth>=cut && needed>0){
            Mask reach=bit(w);
            while(true){Mask next=reach|(adjacent(reach)&free);if(reach==next)break;reach=next;}
            Mask available=reach&free;
            bool w_even=bool(bit(w)&even_vertices);
            if(size(available&even_vertices)<(needed+!w_even)/2 ||
               size(available&~even_vertices)<(needed+w_even)/2 || forest_bound(available)<needed) {
                ++component_closes;continue;
            }
        }
        solve(depth+1,std::max(used,i+1),w,next_ban,rank);
    }
}
int main(int argc,char**argv){
    if(argc<6 || argc>7){std::cerr<<"dimension target cut first-rank-or-minus-one stop-depth [exclusive-last-rank]\n";return 2;}
    dim=std::stoi(argv[1]);target=std::stoi(argv[2]);cut=std::stoi(argv[3]);
    rank_filter=std::stoi(argv[4]);stop_depth=std::stoi(argv[5]);
    rank_end = argc==7 ? std::stoi(argv[6]) : rank_filter+1;
    use_strong_bounds=std::getenv("SNAKE_BASIC")==nullptr;
    assert(4<=dim && dim<=7 && cut<=stop_depth && stop_depth<=target && target<64);
    init();solve(0,0,0,0,-1);
    std::cout<<"ranks "<<rank_total<<" target hits "<<found<<" forest closes "<<forest_closes<<" component closes "<<component_closes<<"\n";
    for(int i=0;i<=target;++i)if(calls[i])std::cout<<i<<' '<<calls[i]<<' '<<passed[i]<<' '<<clipped[i]<<'\n';
}
