// Exact independent certificate audit. No candidate-search code.
// Partition every ternary vector as u = a - b, with disjoint coordinates.
// Orient by s(u)=sum_j (u M)_j. For positive scores a strict negative
// coordinate would appear against a prefix maximum. Count all zeros too.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using I=int64_t;
using Vec=array<I,27>;
int n;
Vec M[27], X[27];
struct Item {I key; int p,q;};
struct Part {
    vector<Vec> lo,hi;
    vector<Item> items;
    vector<Vec> gen(int first,int last){
        vector<Vec> t(1,Vec{});
        for(int i=first;i<last;++i){
            int len=t.size();
            t.resize(3*len);
            for(int a=0;a<len;++a)for(int j=0;j<n;++j){
                t[len+a][j]=t[a][j]+M[i][j];
                t[len*2+a][j]=t[a][j]-M[i][j];
            }
        }
        return t;
    }
    Part(int l,int r) {
        int k=(l+r)/2;
        lo=gen(l,k);hi=gen(k,r);
        items.reserve(lo.size()*hi.size());
        for(int i=0;i<(int)lo.size();i++)for(int j=0;j<(int)hi.size();j++){
            I key=0;
            for(int h=0;h<n;h++)key+=lo[i][h]+hi[j][h];
            items.push_back({key,i,j});
        }
        sort(items.begin(),items.end(),[](Item x,Item y){return x.key<y.key;});
    }
    I val(const Item &s,int j)const{return lo[s.p][j]+hi[s.q][j];}
};
int main(){
  for(int expected=9;expected<=27;++expected){
    I d;cin>>n>>d;assert(cin && n==expected && d>0);
    __int128 sum=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){cin>>X[i][j];assert(abs(X[i][j])<=1);}
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){cin>>M[i][j];assert(M[i][j]>0);sum+=M[i][j];}
    assert(cin && sum<((__int128)1<<62));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
       I u=0;for(int k=0;k<n;k++)u+=X[i][k]*M[k][j];
       assert(u==d*(i==j));
    }
    Part A(0,n/2),B(n/2,n);
    Vec mx,cnt{};mx.fill(numeric_limits<I>::min());
    I pos=0,equal=0,zeros=0,t=0;
    for(const auto &a:A.items){
        while(t<(I)B.items.size() && B.items[t].key<a.key){
            const auto &b=B.items[t++];
            for(int j=0;j<n;j++){
                I v=B.val(b,j);
                if(v>mx[j]){mx[j]=v;cnt[j]=1;}
                else if(v==mx[j])++cnt[j];
            }
        }
        for(I u=t;u<(I)B.items.size() && B.items[u].key==a.key;u++){
            assert(a.p==0 && a.q==0 && B.items[u].p==0 && B.items[u].q==0);
            equal++;
        }
        pos+=t;
        for(int j=0;j<n;j++){
            I v=A.val(a,j);
            assert(v>=mx[j]);
            if(v==mx[j])zeros+=cnt[j];
        }
    }
    I all=1;for(int i=0;i<n;i++)all*=3;
    assert(pos*2+1==all && equal==1 && zeros==n*(n-1));
    // X M = d Id already supplies n*(n-1) zero incidences on the positive side.
    cout<<"n="<<n<<" ternary="<<all<<" positive="<<pos<<" score0="<<equal
        <<" minuses_on_positive=0 zero_incidence="<<zeros<<" PASS"<<endl;
  }
}
