#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <array>
using U=uint64_t;
std::array<U,48> lines;
std::unordered_map<U,uint16_t> frequency;
void enumerate(U covered,int start){
    ++frequency[covered];
    for(int j=start;j<48;j++)
        if(!(covered&lines[j]))enumerate(covered|lines[j],j+1);
}
int main(){
    for(int i=0;i<64;i++){
      int x=i/16,y=i/4%4,z=i%4;
      lines[4*y+z]|=1ull<<i;
      lines[16+4*x+z]|=1ull<<i;
      lines[32+4*x+y]|=1ull<<i;
    }
    frequency.reserve(4700000);
    enumerate(0,0);
    std::array<U,46> histogram{};U count=0,total=0;
    for(auto const& [m,v]:frequency){assert(v<=45);++histogram[v];count+=v;U x=v;total+=x*x*x*x;}
    assert(count==4938300 && frequency.size()==4596366 && frequency.at(~U(0))==45 && total==25485872);
    std::cout<<"3D packings "<<count<<", distinct domains "<<frequency.size()<<", full3 "<<frequency.at(~U(0))<<", full4 "<<total<<"\n";
    for(unsigned k=1;k<histogram.size();++k)if(histogram[k])std::cout<<k<<" "<<histogram[k]<<"\n";
}
