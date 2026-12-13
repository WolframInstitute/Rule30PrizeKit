#include <vector>
#include <string>
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <fstream>
using namespace std;
vector<array<int,2>> F;
vector<unsigned char> code,vis;
using Nodes=vector<int>;
Nodes go(Nodes a,int g){
  Nodes b; for(int k=1;k<=3*g;k++){
    b.clear();for(int i:a)for(int j:F[i])if(j>=0&&code[j]/2==k%(3*g)&&!vis[j]){vis[j]=1;b.push_back(j);}
    for(int j:b)vis[j]=0;
    a.swap(b);if(a.empty())break;
  }return a;
}

Nodes block(Nodes a,int m){
  for(int k=0;k<m;k++) a=go(move(a),8);
  a=go(move(a),15);
  sort(a.begin(),a.end());return a;
}
int main(int argc,char**argv){
 assert(argc==2);
 ifstream in(argv[1],ios::binary);int n;in.read((char*)&n,4);assert(in.good());
 assert(n==55284640);
 F.resize(n);code.resize(n);vis.resize(n);
 in.read((char*)F.data(),8*n);in.read((char*)code.data(),n);assert(in.good());
 Nodes a;for(int i=0;i<n;i++)if(code[i]/2==0)a.push_back(i);
 a=go(move(a),15);assert(a.size()==16772);
 Nodes s16, s19;
 for(int m=0;m<=27;m++){
   auto y=go(a,15);
   cout<<"8-count "<<m<<" intermediate "<<a.size()<<" finishes "<<y.size()<<endl;
   assert(y.empty()==(m<16||m==18||m==20||m==21||m==27));
   sort(y.begin(),y.end());
   if(m==16)s16=move(y);
   if(m==19)s19=move(y);
   a=go(move(a),8);
 }
 assert(s16.size()==6085 && s19.size()==15027);
 for(int i:{16,19})for(int j:{16,19}){
   const Nodes& x=i==16?s16:s19;
   const Nodes& y=j==16?s16:s19;
   auto z=block(x,j);
   assert(z==y);
   cout<<i<<" then "<<j<<" full endpoint set "<<y.size()<<endl;
 }
}
