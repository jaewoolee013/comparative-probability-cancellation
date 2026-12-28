// Standalone proof reader. No generator/Lean includes, no packed arithmetic.
// The initial state is derived from positive, descending singleton probabilities.
#include <array>
#include <bitset>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int D=7, N=2187, Z=1093;
using Bits=bitset<N>;
using V=array<int,D>;
V v[N]; Bits ok[N];
long long cnt[5]={},terms=0;
int m=-1,k=-1;
void req(bool h,const char*msg){if(!h){cerr<<"REJECT module "<<m<<" block "<<k<<" "<<msg<<"\n";exit(1);}}
Bits state(string s){
 Bits b;
 for(char c:s){
  int digit=(c>='0'&&c<='9')?c-'0':(c>='a'&&c<='f'?c-'a'+10:16);
  req(digit<16&&(b>>(N-4)).none(),"hex overflow");
  b<<=4; b|=Bits(digit);
 }
 req(!b[Z],"null direction");return b;
}
struct Reader{
 string s;size_t a=0;
 void skip(){while(a<s.size()&&(s[a]==' '||s[a]=='\r'||s[a]=='\t'))++a;}
 int num(){skip();int x=0;size_t i=a;
  while(a<s.size()&&s[a]>='0'&&s[a]<='9'){
   x=x*10+(s[a++]-'0');req(x<=100000,"oversize token");
  }
  req(i<a,"bad token");return x;
 }
 int vec(){int x=num();req(x<N&&x!=Z,"illegal direction");return x;}
};
unordered_map<unsigned long long,Bits> cache;
void walk(Bits S, Reader &r,const vector<Bits> &base,vector<int> &uses,int depth){
 req(depth<4096,"depth");
 for(;;){
  auto op=r.num();req(op<=4,"unknown rule");++cnt[op];
  if(op==0){
   int sum=0;unsigned long long key=0;V p;
   for(int &b:p){b=r.num();sum+=b;key=key*512+b;}
   req(p[0]>0&&sum<=511,"bad weight");
   auto it=cache.find(key);
   if(it==cache.end()){
    Bits positive;
    for(int i=0;i<N;i++){
     int dot=0;for(int j=0;j<D;j++)dot+=v[i][j]*p[j];
     if(dot>0)positive.set(i);
    }
    if(cache.size()>160000)cache.clear();
    it=cache.emplace(key,positive).first;
   }
   req((it->second & ~S).none(),"unforced positive direction at leaf");return;
  }
  if(op==4){
   int t=r.num();req(t<(int)base.size(),"forward reference");
   req((base[t]&~S).none(),"missing premise");++uses[t];return;
  }
  int x=r.vec();
  if(op==1){
   Bits left=S;left.set(x);walk(left,r,base,uses,depth+1);
   S.set(N-1-x);
  }else if(op==2){
   req(S[x],"step missing direction");
   Bits y=S&ok[x];
   S|=x>=Z ? (y<<(x-Z)):(y>>(Z-x));
  }else{
   int d=r.num(),n=r.num();terms+=n;
   req(d>=1&&d<=511&&n<=6&&n>0,"bad conic size");
   V w={};int size=d;
   for(int i=0;i<n;i++){
    int y=r.vec(),c=r.num();size+=c;req(c>0&&S[y]&&size<=511,"bad conic premise");
    for(int j=0;j<D;j++)w[j]+=v[y][j]*c;
   }
   for(int j=0;j<D;j++)req(w[j]==d*v[x][j],"conic equality failed");
   S.set(x);
  }
 }
}
string line(ifstream &in){string s;req(bool(getline(in,s)),"premature EOF");return s;}
void run(Bits b, ifstream &in,const vector<Bits>&base,vector<int>&uses){
 Reader r{line(in)};walk(b,r,base,uses,0);r.skip();req(r.a==r.s.size(),"unused tokens");
}
int main(int argc,char**argv){
 req(argc==2,"expected certificate dir");string path=string(argv[1])+"/";
 for(int i=0;i<N;i++){int x=i;for(int &j:v[i]){j=x%3-1;x/=3;}}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){
  bool good=true;for(int j=0;j<D;j++)if(abs(v[x][j]+v[y][j])>1)good=false;
  if(good)ok[x].set(y);
 }
 ifstream top(path+"top.txt");int n=stoi(line(top));req(n>0&&n<=50000,"bad module count");
 vector<Bits> roots;vector<int> refs(n);
 long long blocks=0;
 for(m=0;m<n;m++){
  ifstream in(path+"m"+to_string(m)+".txt");int count=stoi(line(in));req(count>=0&&count<10000,"bad block count");
  vector<Bits> pre;vector<int> used(count);
  for(k=0;k<=count;k++){
   auto b=state(line(in));run(b,in,pre,used);
   if(k==count){req(b==state(line(top)),"module root mismatch");roots.push_back(b);}
   else pre.push_back(b);
  }
  blocks+=count;
  for(int x:used)req(x==1,"block use count");
  string end;req(!getline(in,end),"extra module record");
 }
 Bits root;
 for(int h=1;h<=729;h*=3){root.set(Z+h);if(h<729)root.set(Z+h-3*h);}
 req(root==state(line(top)),"root must contain precisely positivity and descending singletons");
 run(root,top,roots,refs);
 string end;req(!getline(top,end),"extra top record");
 for(int x:refs)req(x==1,"module use count");
 req(cnt[1]+1==cnt[0],"tree count");
 cout<<"DIRECT_OK modules="<<n<<" linked_subtrees="<<blocks<<" root_premises="<<root.count()
 <<" leaves="<<cnt[0]<<" forks="<<cnt[1]<<" steps="<<cnt[2]<<" cones="<<cnt[3]<<" terms="<<terms<<" links="<<cnt[4]<<"\n";
}
