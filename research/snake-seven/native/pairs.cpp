#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Bits=uint64_t;
Bits neighborhood[64];
std::array<std::vector<Bits>,28> paths;
uint64_t nodes=0;
Bits bit(int x){return Bits(1)<<x;}
void grow(int depth,int x,int used,Bits forbidden,Bits selected){
    ++nodes;if(depth>=20)paths[depth].push_back(selected);
    if(depth==27)return;
    for(int i=0;i<std::min(6,used+1);++i){
        int next=x^(1<<i);
        if(!(forbidden & bit(next)))
            grow(depth+1,next,std::max(used,i+1),forbidden|neighborhood[x],selected|bit(next));
    }
}
Bits permute(Bits b,const std::array<int,6>& axes){
    Bits out=0;
    while(b){int x=__builtin_ctzll(b);b&=b-1;int y=0;
        for(int i=0;i<6;++i)if(x&(1<<i))y|=1<<axes[i];
        out|=bit(y);}
    return out;
}
int main(){
    for(int v=0;v<64;++v){
        neighborhood[v]=bit(v);
        for(int i=0;i<6;++i)neighborhood[v]|=bit(v^(1<<i));
    }
    grow(0,0,0,0,1);
    for(int k=20;k<=27;++k)std::cout<<k<<" canonical paths "<<paths[k].size()<<std::endl;
    assert(paths[27].empty());
    for(int combined=52;combined>=46;--combined){
        bool success=false;
        for(int a=26;a>=0;--a){
            int b=combined-a;if(b>a || b>26 || b<20)continue;
            for(Bits x:paths[a]){
                std::array<int,6> axes{0,1,2,3,4,5};
                do{
                    Bits m=permute(x,axes)&~Bits(1);
                    for(Bits y:paths[b]){
                        if((m&y)==0){
                            std::cout<<"witness pieces "<<a<<" "<<b<<" "<<(m|1)<<" "<<y<<std::endl;
                            success=true;break;}
                    }
                    if(success)break;
                }while(std::next_permutation(axes.begin(),axes.end()));
                if(success)break;
            }
            if(success)break;
        }
        std::cout<<"intra edges "<<combined<<" compatible "<<success<<std::endl;
        if(success)break;
    }
    std::cout<<"total DFS states "<<nodes<<std::endl;
}
