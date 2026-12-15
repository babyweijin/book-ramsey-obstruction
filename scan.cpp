// Exhaustive multiplier-orbit search for nearly diagonal book Ramsey graphs.
// Compile with g++ -std=c++14 -O3 search.cpp -o search
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <fstream>
#include <numeric>
#include <cstdlib>
#include <cstdint>
#include <cassert>
using namespace std;
using VI=vector<int>;
const int MX=600;
struct Record{array<short,MX> bound;VI a;int d;};
int n,q,h,k;
vector<VI> U,V;
vector<Record> rec;
int seen[MX],x[MX*2],best;
long long na,nb;
VI shifts,dx;
vector<VI> orbits(bool sym){
 fill(seen,seen+q,0); vector<VI> R;
 for(int i=sym;i<q;i++)if(!seen[i]){
  VI orbit;
  int j=i;
  do{seen[j]=1;orbit.push_back(j);j=k*j%q;}while(j!=i);
  if(sym&&!seen[q-i])for(int a=orbit.size()-1;a>=0;a--){int z=q-orbit[a];seen[z]=1;orbit.push_back(z);}
  R.push_back(orbit);
 }
 sort(R.begin(),R.end(),[](const VI&a,const VI&b){return a.size()>b.size();});return R;
}
void emit(const VI&a){for(auto i:a)cout<<i<<",";cout<<"\n";}
int corr(int d){int r=0;for(int i=0;i<q;i++)r+=x[i]&x[i+d];return r;}
void leaf(bool sym,int size){
 if(sym){
  na++;Record rr{};rr.d=size-h;
  for(int i=0;i<q;i++)if(x[i])rr.a.push_back(i);
  for(int l=0;l<(int)U.size();l++){
   int d=shifts[l];rr.bound[l]=h+2*rr.d-(2*rr.d+1)*x[d]-corr(d);
  }
  rec.push_back(rr);return;
 }
 nb++;int m=U.size();
 for(int i=0;i<m;i++)dx[i]=corr(shifts[i]);
 for(const auto &r:rec){
  int val=0;
  for(int i=0;i<m;i++){
   int ex=dx[i]-r.bound[i];
   if(ex>0){val+=ex*(int)U[i].size()/2;if(val>=best)break;}
  }
  if(val<best){
   best=val;
   if(best==0){
     cout<<"FOUND n="<<n<<" k="<<k<<" d="<<r.d<<"\nA=";emit(r.a);
     VI B;for(int i=0;i<q;i++)if(x[i])B.push_back(i);
     cout<<"B=";emit(B);cout.flush();return;
   }
  }
 }
}
void enumerate(bool sym,int i,int size,int left){
 if(best==0)return;
 if(size>h || (sym? (size+left<h&&3*(h-size-left)*(h-size-left)>h) : (size+left<h)))return;
 const auto &os=sym?U:V;
 if(i==(int)os.size()){leaf(sym,size);return;}
 const VI &orb=os[i];int s=orb.size();
 enumerate(sym,i+1,size,left-s);
 for(int j:orb)x[j]=x[j+q]=1;
 enumerate(sym,i+1,size+s,left-s);
 for(int j:orb)x[j]=x[j+q]=0;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
 auto old=cout.rdbuf(out.rdbuf());
 while(in>>n>>k){
  h=n-1;q=2*h+1;assert(q<MX&&__gcd(q,k)==1);
  U=orbits(true);V=orbits(false);
  shifts.clear();rec.clear();best=1000000;na=nb=0;
  for(const auto &u:U)shifts.push_back(u[0]);dx.resize(U.size());
  enumerate(true,0,0,q-1);
  enumerate(false,0,0,q);
  cout<<n<<" "<<k<<" "<<na<<" "<<nb<<" "<<best<<endl;
 }
 cout.rdbuf(old);
}
