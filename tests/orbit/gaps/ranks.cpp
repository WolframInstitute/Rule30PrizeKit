// No dependence on lift.cpp. Each node carries the successor under each bit supplied
// on the right. Use Kosaraju for synthesis and check only local rank inequalities.
// A negative table entry means an illegal step. All clock units are physical ticks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <fstream>
#include <string>
using namespace std;
using Row = array<int,2>;
struct Strip {
 long long budget[18]={};
 vector<Row> F;
 vector<unsigned char> code; // 2*clock + last bit
 void initial(){
   for (int h=0;h<51;h++) for(int x:{0,1}){
     Row r{-1,-1};
     for(int b:{0,1}){
       if(h%3==0 && (x==0)!=(h==0)) continue;
       int y=(h%3!=0)^(x|b);
       int k=h+1;
       if(k%3==0 && y==0){if(k<18)continue;k=0;}
       if(k<51)r[b]=2*k+y;
     }
     F.push_back(r);code.push_back(2*h+x);
   }
 }
 void extend(){
   int n=F.size();
   F.resize(2*n);code.resize(2*n);
   for(int i=n-1;i>=0;i--){
     int x=code[i]&1,h=code[i]/2;auto r=F[i];
     for(int y:{0,1}){
       int j=2*i+y,k=r[y];code[j]=2*h+y;
       F[j]=(k<0?Row{-1,-1}:Row{2*k+(x^y),2*k+1-x});
     }
   }
 }
 vector<int> synthesize(){
   int n=F.size();
   vector<int> offsets(n+1),fin;fin.reserve(n);
   for(auto r:F)for(int y:r)if(y>=0)offsets[y]++;
   int m=0;for(auto &a:offsets){m+=a;a=m;}
   vector<int> prev(m);
   for(int i=0;i<n;i++)for(int y:F[i])if(y>=0)prev[--offsets[y]]=i;
   vector<int> stack;
   vector<unsigned char> seen(n);
   for(int i=0;i<n;i++)if(!seen[i]){
     stack.push_back(i);
     while(!stack.empty()){
       int u=stack.back();auto &a=seen[u];
       if(a>=2){fin.push_back(u);stack.pop_back();}
       else {int v=F[u][a++];if(v>=0&&!seen[v])stack.push_back(v);}
     }
   }
   assert((int)fin.size()==n);
   int next=n;
   vector<int> rank(n,-1);
   for(int i=n-1;i>=0;i--){
     int q=fin[i];if(rank[q]>=0)continue;
     --next;rank[q]=next;stack.push_back(q);
     while(!stack.empty()){
       int u=stack.back();stack.pop_back();
       for(int p=offsets[u];p<offsets[u+1];p++){
         int v=prev[p];if(rank[v]<0){rank[v]=next;stack.push_back(v);}
       }
     }
   }
   return rank;
 }
 // This verification needs no SCC algorithm. Only equal-rank edges are
 // retained. For an infinite path ranks eventually stop changing.
 void certify(vector<int>&r,int w){
   int n=F.size(); assert((int)r.size()==n);
   vector<int> map(n,-1);
   for(int i=0;i<n;i++){
     int g=(code[i]/2+1)/3;
     bool drop=false;
     for(int &j:F[i])if(j>=0){
       if(code[j]/2==0 && r[j]!=r[i])drop=true;

       assert(r[j]<=r[i]);
       if(r[i]==r[j])map[i]=map[j]=0;
       else j=-1;
   }
     if(drop)++budget[g];
   }
   int cnt=0;unsigned mask=0; int count15=0;int64_t edges=0;
   for(auto &k:map)if(k==0)k=cnt++;
   for(int i=0;i<n;i++)if(map[i]>=0){
     Row row=F[i];
     edges+=(row[0]>=0)+(row[1]>=0 && row[1]!=row[0]);
     for(int &j:row)if(j>=0){
       if(code[j]/2==0){
         assert((code[i]/2+1)%3==0);
         mask|=1u<<((code[i]/2+1)/3);
         count15+=(code[i]/2+1==45);
       }
       assert(map[j]>=0);j=map[j];
     }
     F[map[i]]=row;
   }
   for(int i=0;i<n;i++)if(map[i]>=0)code[map[i]]=code[i];
   code.resize(cnt);F.resize(cnt);
   cout<<"width "<<w<<" candidates "<<n<<" retained "<<cnt<<" edges "<<edges<<" returns";
   for(int k=0;k<18;k++)if(mask>>k&1)cout<<" "<<k;
   cout<<" inputs15 "<<count15<<endl;
   if(w==68){
     assert(mask==((1u<<8)|(1u<<15)));
     long long total=0;
     for(int g=6;g<=17;g++)if(g!=8&&g!=15){
       cout<<"bad gap "<<g<<" cost "<<budget[g]<<endl;
       total+=budget[g];
     }
     assert(total==37270);
     cout<<"total "<<total<<endl;
   }
 }
 void save(string path){
   ofstream out(path,ios::binary);int n=F.size();
   out.write((char*)&n,4);out.write((char*)F.data(),8*n);out.write((char*)code.data(),n);
   assert(out.good());
 }
};
int main(int argc,char**argv){
 static_assert(sizeof(int)==4 && sizeof(Row)==8);
 int limit=stoi(argv[1]);Strip s;
 string mode=argc>2?argv[2]:"check";fstream file;
 if(mode=="emit"||mode=="replay")file.open(argv[3],ios::binary|(mode=="emit"?ios::out:ios::in));
 for(int w=1;w<=limit;w++){
   if(w==1)s.initial();else s.extend();
   vector<int> r;
   if(mode=="replay"){
     r.resize(s.F.size());file.read((char*)r.data(),r.size()*4);assert(file.good());
   }else{
     r=s.synthesize();
     if(mode=="emit"){file.write((char*)r.data(),r.size()*4);assert(file.good());}
   }
   s.certify(r,w);
   if(mode=="graph"&&(w==68||w==72||w==limit))s.save("graph"+to_string(w)+".bin");
   if(s.F.empty()||s.F.size()>65000000)break;
 }
}
