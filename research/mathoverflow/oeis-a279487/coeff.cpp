#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc,char**argv) {
  const uint32_t limit=argc==2?std::strtoul(argv[1],nullptr,10):64674419;
  std::vector<__int128> values(limit+1); values[0]=1;
  uint64_t reach=0;
  for(uint64_t k=1;k*k*k*k<=limit;++k) {
    const uint64_t w=k*k*k*k;
    reach=std::min<uint64_t>(limit,reach+w);
    for(uint64_t j=reach;j>=w;--j) values[j]-=values[j-w];
    if(k%10==0) std::fprintf(stderr,"completed k=%llu\n",(unsigned long long)k);
  }
  uint64_t zeros=0,last=0; __int128 peak=0;
  for(uint32_t j=0;j<=limit;++j) {
    if(!values[j]){++zeros;last=j;}
    peak=std::max(peak,values[j]>=0?values[j]:-values[j]);
  }
  bool fits=peak<=INT64_MAX;
  std::printf("target=%u coefficient_zero=%s zero_count=%llu last_zero=%llu max_abs=%lld all_coefficients_fit_int64=%d\n",limit,values[limit]==0?"true":"false",(unsigned long long)zeros,(unsigned long long)last,fits?(long long)peak:-1, fits);
}
