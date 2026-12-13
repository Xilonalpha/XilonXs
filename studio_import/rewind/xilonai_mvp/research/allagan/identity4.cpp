#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <array>
using U=uint64_t;
std::vector<U> submasks(std::vector<U> const& cols) {
    std::vector<U> a{0};
    for (U v:cols) {
        size_t k=a.size();
        for(size_t j=0;j<k;j++) a.push_back(a[j]|v);
    }
    return a;
}
int main() {
    std::array<U,16> xlines{};
    for(int y=0;y<4;y++) for(int z=0;z<4;z++)
        for(int x=0;x<4;x++) xlines[4*y+z]|=U(1)<<(16*x+4*y+z);
    std::unordered_map<U,uint16_t> M;
    M.reserve(4700000);
    U packs=0;
    for(unsigned sel=0;sel<(1u<<16);++sel) {
        int busyY=0,busyZ=0; U fixed=0;
        for(int y=0;y<4;y++) for(int z=0;z<4;z++) if(sel>>(4*y+z)&1) {
            busyY|=1<<y; busyZ|=1<<z; fixed|=xlines[4*y+z];
        }
        std::vector<U> ya,za;
        for(int z=0;z<4;z++) if(!(busyZ>>z&1)) ya.push_back(U(0x1111)<<z);
        for(int y=0;y<4;y++) if(!(busyY>>y&1)) za.push_back(U(0xf)<<(4*y));
        auto Y=submasks(ya), Z=submasks(za);
        Y.insert(Y.end(),Z.begin()+1,Z.end());
        for(U a:Y) for(U b:Y) for(U c:Y) for(U d:Y) {
            ++M[fixed|a|(b<<16)|(c<<32)|(d<<48)]; ++packs;
        }
    }
    std::array<U,46> dist{};
    U all4=0,all3=0,check=0;
    for(auto const& [m,v]:M) {
        assert(v<=45); ++dist[v];
        U x=v; all4+=x*x*x*x; check+=x;
        if(m==~U(0)) all3=v;
    }
    assert(check==packs);
    assert(packs==4938300 && M.size()==4596366 && all3==45 && all4==25485872);
    std::cout<<"3D packings "<<packs<<", distinct domains "<<M.size()<<", full3 "<<all3
             <<", full4 "<<all4<<"\n";
    for(unsigned k=1;k<dist.size();++k)if(dist[k])std::cout<<k<<" "<<dist[k]<<"\n";
}
