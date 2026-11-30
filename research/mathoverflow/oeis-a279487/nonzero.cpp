#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc,char**argv) {
  if(argc!=3)return 2;
  const uint64_t start=std::strtoull(argv[1],nullptr,10);
  const uint64_t limit=std::strtoull(argv[2],nullptr,10);
  if(start>limit || limit>4000000000ULL)return 2;
  std::vector<uint64_t> values(limit+1);values[0]=1;
  uint64_t reach=0;
  for(uint64_t k=1;k*k*k*k<=limit;++k) {
    const uint64_t w=k*k*k*k;reach=std::min(limit,reach+w);
    for(uint64_t j=reach;j>=w;--j)values[j]-=values[j-w];
    if(k%20==0)std::fprintf(stderr,"through factor %llu\n",(unsigned long long)k);
  }
  uint64_t earlier=0,later=0,last=0;
  for(uint64_t j=0;j<=limit;++j)if(values[j]==0){
    last=j;
    if(j<=start)++earlier;else{++later;std::printf("candidate=%llu\n",(unsigned long long)j);}
  }
  std::printf("modulus=2^64 cutoff=%llu limit=%llu zeros_at_or_below_cutoff=%llu zero_residues_above_cutoff=%llu last_zero_residue=%llu\n",
    (unsigned long long)start,(unsigned long long)limit,(unsigned long long)earlier,(unsigned long long)later,(unsigned long long)last);
}
