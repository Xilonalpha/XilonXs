#include <cstdint>
#include <array>
#include <vector>
#include <iostream>
#include <unordered_map>
#include <stdexcept>
#include <gmpxx.h>
#include <algorithm>
using Int=mpz_class;
using W=uint64_t;
struct Limit {};
template<int B> struct S {
 std::array<W,B>a{};
 W& operator[](int i){return a[i];}
 W operator[](int i)const{return a[i];}
 bool operator==(S const& b)const{return a==b.a;}
 bool subset(S const&b)const {for(int j=0;j<B;j++)if(a[j]&~b[j])return false;return true;}
 S remove(S const&b)const {S t;for(int j=0;j<B;j++)t[j]=a[j]&~b[j];return t;}
 S joined(S const&b)const{S t;for(int j=0;j<B;j++)t[j]=a[j]|b[j];return t;}
 void set(int j){a[j/64]|=W(1)<<(j%64);}
 bool empty()const{for(W x:a)if(x)return false;return true;}
 template<class F> void iter(F f) const {for(int j=0;j<B;j++)for(W x=a[j];x;x&=x-1)f(j*64+__builtin_ctzll(x));}
 struct Hash{size_t operator()(S const&s)const{W h=0x9e3779b97f4a7c15ull;for(auto u:s.a)h^=u+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;}};
};
template<int B> struct Solver {
 using A=S<B>;
 std::vector<std::vector<int>> at; std::vector<A> cols; long steps=0,limit;
 std::unordered_map<A,Int,typename A::Hash> cache;
 Solver(int n, int m,long lim):at(n),cols(m),limit(lim){
   for(int r=0;r<m;r++){int k,p;std::cin>>k;while(k--){std::cin>>p;at[p].push_back(r);cols[r].set(p);}}
 }
 Int f(A u,unsigned depth=0) {
   if(u.empty())return 1;
   auto key=cache.find(u);if(key!=cache.end())return key->second;
   if(++steps>limit)throw Limit{};
   unsigned best=1u<<30; int pivot=-1;
   u.iter([&](int i){
     if(best==0)return;
     unsigned n=0;
     for(int r:at[i])if(cols[r].subset(u) && ++n>=best)break;
     if(n<best){best=n;pivot=i;}
   });
   if(!best){cache.emplace(u,0);return 0;}
   if(best>1 && (depth%8)==0){
      A C;C.set(pivot);
      for(A scan=C;!scan.empty();){
        A next=C;
        scan.iter([&](int i){for(int r:at[i])if(cols[r].subset(u))next=next.joined(cols[r]);});
        scan=next.remove(C);C=next;if(C==u)break;
      }
      if(!(C==u)){
        Int result=f(C,depth+1);
        if(result!=0)result*=f(u.remove(C),depth+1);
        cache.emplace(u,result);return result;
      }
   }
   Int count=0;
   for(int j:at[pivot])if(cols[j].subset(u))count+=f(u.remove(cols[j]),depth+1);
   cache.emplace(u,count);return count;
 }
};
template<int B> void run(int n,int m,long lim){
 Solver<B>s(n,m,lim);S<B> init;for(int k=0;k<n;k++)init.set(k);
 try{auto c=s.f(init);std::cout<<c<<" "<<s.steps<<"\n";}
 catch(Limit const&){std::cout<<"null "<<s.steps<<"\n";}
}
int main(int argc,char** argv){
 if(argc!=2)return 2;
 long lim=std::stol(argv[1]);int n,m;
 while(std::cin>>n>>m){
  if(n<=64)run<1>(n,m,lim);else if(n<=128)run<2>(n,m,lim);
  else if(n<=256)run<4>(n,m,lim);else if(n<=512)run<8>(n,m,lim);
  else run<16>(n,m,lim);
  std::cout.flush();
 }
}
