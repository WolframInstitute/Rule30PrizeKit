// Column-by-column extension of a recurrent time graph, at single physical ticks.
// Each vertex stores the two outermost columns (bit 0 is the easternmost).
// A vertex also has a pulse clock or a position in the union of permitted loops.
#include <iostream>
#include <vector>
#include <functional>
#include <algorithm>
#include <cassert>
#include <string>
#include <array>
using namespace std;
bool trim=false;
struct V {int h; int a,b; unsigned char x;};
struct Arc {int s,t;};
struct Graph {
 vector<V> v;
 vector<int> e;
 void set(vector<Arc>&edges){
   for(auto q:edges) v[q.s].b++;
   int z=0;
   for(auto &u:v){int l=u.b;u.a=u.b=z;z+=l;}
   e.resize(z);
   for(auto q:edges) e[v[q.s].b++]=q.t;
 }
 void cyclic(){
   int n=v.size(),cnt=0,id=0; vector<int> num(n,-1),low(n),active,call,comp(n,-1),ptr(n),sizes;
   for(int i=0;i<n;i++) if(num[i]<0){
     call.push_back(i);
     while(!call.empty()){
       int x=call.back();
       if(num[x]<0){num[x]=low[x]=cnt++; active.push_back(x); ptr[x]=v[x].a;}
       if(ptr[x]<v[x].b){int y=e[ptr[x]++];
         if(num[y]<0){call.push_back(y);continue;}
         if(comp[y]==-1)low[x]=min(low[x],num[y]);
         continue;
       }
       if(num[x]==low[x]){
         int a=0,y;
         do{y=active.back();active.pop_back();comp[y]=id;++a;}while(y!=x);
         ++id;sizes.push_back(a);
       }
       call.pop_back();if(!call.empty()){int p=call.back();low[p]=min(low[p],low[x]);}
     }
   }
   vector<unsigned> m(id);
   for(int i=0;i<n;i++)if(v[i].h%3==2)for(int p=v[i].a;p<v[i].b;p++)if(comp[e[p]]==comp[i]&&v[e[p]].h==0)m[comp[i]]|=1u<<(v[i].h/3+1);
   int k=0;
   if(trim){
     int cntAll=0,cntBad=0;
     for(int i=0;i<id;i++)if(sizes[i]>1){
       cntAll+=sizes[i];
       if(__builtin_popcount(m[i])<=1)sizes[i]=0;
       else {cntBad+=sizes[i];cout<<" SCC("<<sizes[i]<<","<<m[i]<<")";}
     }
     cout<<" bad/all "<<cntBad<<"/"<<cntAll<<" | ";
   }
   for(int i=0;i<n;i++)num[i]=sizes[comp[i]]>1?k++:-1; // clock mod 3, no self-loops
   int pos=0;
   for(int i=0;i<n;i++)if(num[i]>=0){
     V t=v[i];int a=pos;
     for(int p=t.a;p<t.b;p++)if(comp[e[p]]==comp[i])e[pos++]=num[e[p]];
     t.a=a;t.b=pos;v[num[i]]=t;
   }
   v.resize(k);e.resize(pos);
 }
 void lift(){
   Graph g;g.v.reserve(2*v.size());g.e.reserve(3*e.size());
   for(auto q:v)for(int y=0;y<=1;y++){
     int a=g.e.size();
     int next=(q.x>>1)^((q.x&1)|y);
     for(int p=q.a;p<q.b;p++)if((v[e[p]].x&1)==next){
       int z=2*e[p]+((q.x&1)^y);
       g.e.push_back(z);
       if(!y)g.e.push_back(z^1);
     }
     g.v.push_back({q.h,a,(int)g.e.size(),(unsigned char)((q.x*2+y)&3)});
   }
   *this=move(g);
   cyclic();
 }
};
vector<vector<int>> lang;
vector<int> clockage; // age since pulse
Graph start(){
 Graph g;vector<Arc> edges;
 for(int h=0;h<(int)lang.size();h++) for(int b=0;b<2;b++)g.v.push_back({h,0,0,(unsigned char)(b+2*(h%3!=0))});
 for(int i=0;i<(int)g.v.size();i++){
   int h=i/2;
   if(h%3==0&&((i%2==0)!=(clockage[h]==0)))continue;
   for(int z:lang[h])for(int b=0;b<2;b++) if(i%2==0||b==(h%3==0))edges.push_back({i,2*z+b});
 }
 g.set(edges);g.cyclic();return g;
}
void gaps(vector<int> allowed){
 int m=*max_element(allowed.begin(),allowed.end());
 for(int i=0;i<3*m;i++){clockage.push_back(i/3);lang.push_back({});if(i+1<3*m)lang[i].push_back(i+1);}
 for(int a:allowed)lang[3*a-1].push_back(0);
}
void loops(vector<vector<int>> words){
 vector<int> heads,ends;
 for(auto w:words){
   heads.push_back(lang.size());
   for(int a:w)for(int i=0;i<3*a;i++){clockage.push_back(i/3);lang.push_back({(int)lang.size()+1});}
   ends.push_back(lang.size()-1);
 }
 for(int h:ends)lang[h]=heads;
}
int countpath(const Graph &g,vector<int> w){
 vector<int> cur,nxt;vector<char> vis(g.v.size());
 for(int i=0;i<(int)g.v.size();i++)if(g.v[i].h==0)cur.push_back(i);
 for(int a:w)for(int j=1;j<=3*a;j++){
   nxt.clear();
   for(int i:cur)for(int p=g.v[i].a;p<g.v[i].b;p++){int u=g.e[p];if(!vis[u]&&g.v[u].h==j%(3*a)){vis[u]=1;nxt.push_back(u);}}
   for(int u:nxt)vis[u]=0;
   cur.swap(nxt);if(cur.empty())return 0;
 }
 return cur.size();
}
int main(int argc,char** argv){
 string mode=argv[1];int lim=stoi(argv[2]);
 vector<int>A{8,8,15,8,8,13,8,8},B{13,8,8,8,8,15,8,8,8,8,15,8,8,13,8,8};
 vector<int>U=A,V=B;U.insert(U.end(),B.begin(),B.end());V.insert(V.end(),A.begin(),A.end());
 assert(U==V?false:true);
 if(mode=="pairs")loops({U,V});
 else if(mode=="loops")loops({A,B});
 else if(mode=="short")loops({{13,8,8},{15,8,8}});
 else if(mode=="none")gaps({8,12,13,15});
 else if(mode=="all")gaps({6,7,8,9,10,11,12,13,14,15,16,17});
 else {vector<int>v;for(int i=3;i<argc;i++)v.push_back(stoi(argv[i]));gaps(v);}
 trim=mode=="mixed";Graph g=start();
 for(int w=1;w<=lim;w++){
   long bits=0;for(auto s:g.v)if(s.h%3==2)for(int j=s.a;j<s.b;j++)if(!g.v[g.e[j]].h)bits|=1L<<(s.h/3+1);
   cout<<w<<' '<<g.v.size()<<' '<<g.e.size();
   if(mode!="loops"&&mode!="pairs"&&mode!="short"){
     cout<<" [";
     for(int d=0;d<18;d++)if(bits>>d&1)cout<<d<<',';
     cout<<"]";
     if(w>=38 && (w<60||w%5==0))for(auto r:vector<vector<int>>{{8,8,15,8,13},A,B,U,V,{13,8,8},{15,8,8},{12}})cout<<' '<<countpath(g,r);
   }
   cout<<endl;
   if(g.v.empty()||g.v.size()>12500000||w==lim)break;
   g.lift();
 }
}
