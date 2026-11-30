// Two finite checks for cubic deficit D+|L0|=8: degree-two projection packing
// and simultaneous placement of required components and disjoint L1 triples.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Edge = std::pair<int, int>;
Mask bit(int i) { return Mask(1) << i; }
int first(Mask m) { return __builtin_ctzll(m); }
int count(Mask m) { return __builtin_popcountll(m); }

struct Graph {
    std::array<Mask, 64> adj{};
    void toggle(int a, int b) {
        adj[a] ^= bit(b);
        adj[b] ^= bit(a);
    }
    // Target lengths are base, base+4, base+12. Omit the target from the
    // interior, and visit each other vertex at most once.
    bool path(int v, int target, Mask seen, int depth, int goals, int limit) const {
        Mask next = adj[v] & ~seen;
        int length = depth + 1;
        if ((goals & (1 << length)) && (next & bit(target))) return true;
        if (length >= limit) return false;
        for (next &= ~bit(target); next; next &= next - 1) {
            int w = first(next);
            if (path(w, target, seen | bit(w), length, goals, limit)) return true;
        }
        return false;
    }
    bool forbids(int a, int b, int base) const {
        if (!adj[a] || !adj[b]) return false;
        int goals=(1<<base)|(1<<(base+4))|(1<<(base+12));
        return path(a,b,bit(a),0,goals,base+4) || path(a,b,bit(a),0,goals,base+12);
    }
    bool blocksOuter(int a,int b) const {
        constexpr int goals=(1<<4)|(1<<12);
        return path(a,b,bit(a),0,goals,4) || path(a,b,bit(a),0,goals,12);
    }
};

constexpr std::array<int,9> order_cap{0,0,1,3,5,8,10,13,15};
struct Seed {
    int h, e, deficit;
    std::vector<Edge> edges;
    Graph q;
    explicit Seed(std::istream& in) {
        if (!(in >> h >> e) || h < 1 || h > 15 || e < 0) throw std::runtime_error("invalid order");
        deficit = 2*h-e;
        if (deficit < 2 || deficit > 8 || h > order_cap[deficit]) throw std::runtime_error("invalid deficit");
        for (int i=0; i<e; ++i) {
            int a,b;
            if (!(in >> a >> b) || a<0 || a>=b || b>=h || (q.adj[a]&bit(b)))
                throw std::runtime_error("invalid edge");
            edges.emplace_back(a,b);
            q.toggle(a,b);
        }
    }
};

bool compatible(Graph& q, Edge a, Edge b) {
    for (int x : {a.first,a.second})
        for (int y : {b.first,b.second})
            if (x>=0 && x==y) return false;
    if (a.second>=0) q.toggle(a.first,a.second);
    if (b.second>=0) q.toggle(b.first,b.second);
    bool ok=true;
    for (int x : {a.first,a.second})
        for (int y : {b.first,b.second})
            if (x>=0 && y>=0 && q.forbids(x,y,2)) ok=false;
    if (a.second>=0) q.toggle(a.first,a.second);
    if (b.second>=0) q.toggle(b.first,b.second);
    return ok;
}

int packing(Graph& q, const std::vector<Edge>& pairs, int start, int next, int limit) {
    int best=0;
    for (int i=start; i<int(pairs.size()) && int(pairs.size())-i>best && best<limit; ++i) {
        auto [a,b]=pairs[i];
        if (q.forbids(a,b,2)) continue;
        q.toggle(a,next); q.toggle(b,next);
        best=std::max(best,1+packing(q,pairs,i+1,next+1,limit-1));
        q.toggle(a,next); q.toggle(b,next);
    }
    return best;
}

bool bipartite(const Graph& r,int h) {
    std::array<int,16> color{};
    std::vector<int> stack;
    for (int root=0; root<h; ++root) {
        if (color[root]) continue;
        color[root]=1;
        stack.push_back(root);
        while (!stack.empty()) {
            int v=stack.back(); stack.pop_back();
            for (Mask m=r.adj[v]; m; m&=m-1) {
                int w=first(m);
                if (color[w]==color[v]) return false;
                if (!color[w]) { color[w]=-color[v]; stack.push_back(w); }
            }
        }
    }
    return true;
}

void profile(const Seed& seed) {
    Graph q=seed.q, r;
    std::vector<Edge> types, pairs;
    for (int i=0; i<seed.h; ++i) types.emplace_back(i,-1);
    types.insert(types.end(),seed.edges.begin(),seed.edges.end());
    std::vector<bool> active(types.size());
    for (int i=0; i<int(types.size()); ++i)
        for (int j=0; j<i; ++j) {
            if (!compatible(q,types[i],types[j])) continue;
            active[i]=active[j]=true;
            if (i<seed.h) { pairs.emplace_back(i,j); r.toggle(i,j); }
        }
    int p=packing(q,pairs,0,seed.h,order_cap[seed.deficit]-seed.h);
    Graph forbidden, usable;
    for (int a=0; a<seed.h; ++a)
        for (int b=0; b<a; ++b)
            if (q.forbids(a,b,1)) forbidden.toggle(a,b);
    int sponsorSlots=0;
    for (int a=0; a<seed.h; ++a) {
        if (count(q.adj[a])>2) continue;
        bool witness=false;
        for (Mask bs=r.adj[a]&~forbidden.adj[a]; bs; bs&=bs-1) {
            int b=first(bs);
            for (Mask ds=r.adj[a]&r.adj[b]&~forbidden.adj[a]; ds; ds&=ds-1) {
                int d=first(ds);
                if (!(r.adj[a]&~forbidden.adj[b]&~forbidden.adj[d])) continue;
                witness=true;
                usable.adj[a]|=bit(b)|bit(d);
                usable.adj[b]|=bit(a)|bit(d);
                usable.adj[d]|=bit(a)|bit(b);
            }
        }
        if (witness) sponsorSlots+=(4-count(q.adj[a]))/2;
    }
    int edgeEnds=0;
    for (auto m:usable.adj) edgeEnds+=count(m);
    int f=std::min({p,sponsorSlots,edgeEnds/6});
    int boundaries=std::count(active.begin()+seed.h,active.end(),true);
    std::cout<<p<<' '<<f<<' '<<bipartite(r,seed.h)<<' '<<boundaries<<'\n';
}

// Nonnegative labels are old vertices. A negative label -i-1 denotes the
// i-th fresh vertex of a pattern at the current offset.
int fresh(int i) { return -i-1; }
struct Pattern {
    std::vector<Edge> edges;
    Mask sponsors=0;
    int order=0;
    int left=-1, right=-1;
    bool add(Graph& g,int offset) const {
        if (order+offset>59) return false;
        auto vertex=[offset](int i){return i<0 ? offset-i-1 : i;};
        for (int i=0; i<int(edges.size()); ++i) {
            auto [u,v]=edges[i];
            int a=vertex(u), b=vertex(v);
            if (g.forbids(a,b,3)) {
                for (int j=0;j<i;++j) g.toggle(vertex(edges[j].first),vertex(edges[j].second));
                return false;
            }
            g.toggle(a,b);
        }
        return true;
    }
    void undo(Graph& g,int offset) const {
        for (auto [u,v]:edges) g.toggle(u<0?offset-u-1:u,v<0?offset-v-1:v);
    }
};

struct Fragments {
    const Seed& seed;
    Graph g;
    std::vector<Pattern> shortPaths, triples, pentagons;
    std::vector<std::vector<int>> incident;
    std::vector<Mask> obligation;
    struct Result {std::array<int,4> demand; int excess; bool success;};
    std::vector<Result> cache;
    int excessBudget=0;
    std::uint64_t calls=0;
    bool madePentagons=false;
    int coreOrder() const {return seed.h+seed.e;}

    explicit Fragments(const Seed& s) : seed(s),incident(s.e) {
        for (int i=0;i<s.e;++i) {
            auto [u,v]=s.edges[i]; g.toggle(u,s.h+i); g.toggle(v,s.h+i);
        }
        for (int x=0;x<s.e;++x) for (int y=0;y<x;++y)
            for (int length=0;length<=2;++length)
                for (int a=length?0:-1;a<(length?s.h:0);++a)
                    for (int b=length==2?0:-1;b<(length==2?s.h:0);++b)
                        makeShort(x,y,length,a,b);
        for (int a=0;a<s.h;++a) for (int b=0;b<a;++b) for (int c=0;c<s.h;++c) {
            Pattern t;
            t.order=3; t.left=a; t.right=b;
            t.edges={{a,fresh(0)},{c,fresh(1)},{fresh(0),fresh(1)},
                     {b,fresh(2)},{fresh(1),fresh(2)}};
            if (individually(t)) triples.push_back(t);
        }
    }
    bool individually(const Pattern& t) {
        if (!t.add(g,coreOrder())) return false;
        t.undo(g,coreOrder()); return true;
    }
    void makeShort(int x,int y,int length,int a,int b) {
        auto [u,v]=seed.edges[x]; auto [w,z]=seed.edges[y];
        Pattern t; t.left=x; t.right=y; t.order=length;
        for (int color:{u,v,w,z,a,b}) {
            if (color<0) continue;
            int added=(a==color)+(b==color);
            int hits=(u==color)+(v==color)+(w==color)+(z==color)+added;
            if (hits>=2 && count(g.adj[color])+added<=4) t.sponsors|=bit(color);
        }
        if (!t.sponsors) return;
        int l=seed.h+x,r=seed.h+y;
        if (length==0) t.edges={{l,r}};
        if (length==1) t.edges={{a,fresh(0)},{l,fresh(0)},{r,fresh(0)}};
        if (length==2) t.edges={{a,fresh(0)},{l,fresh(0)},{b,fresh(1)},
                                 {fresh(0),fresh(1)},{r,fresh(1)}};
        if (!individually(t)) return;
        int index=shortPaths.size();
        shortPaths.push_back(t);
        incident[x].push_back(index); incident[y].push_back(index);
    }
    void makePentagons() {
        if (madePentagons) return;
        madePentagons=true;
        std::set<std::array<int,5>> seen;
        for (int a=0;a<seed.h;++a) {
            if (count(g.adj[a])>2) continue;
            for (int b=0;b<seed.h;++b) for (int c=0;c<seed.h;++c) for(int d=0;d<seed.h;++d) {
                std::array<int,5> cols{a,a,b,c,d}, canonical=cols;
                bool good=true;
                for (int i=0;i<5;++i) {
                    if (cols[i]==cols[(i+2)%5]) good=false;
                    for (int dir:{-1,1}) {
                        std::array<int,5> perm;
                        for (int j=0;j<5;++j) perm[j]=cols[(i+5+dir*j)%5];
                        canonical=std::min(canonical,perm);
                    }
                }
                if (!good || !seen.insert(canonical).second) continue;
                Pattern t; t.order=5;
                for (int i=0;i<5;++i) {
                    int color=canonical[i];
                    if (color==canonical[(i+1)%5] && count(g.adj[color])<=2) t.sponsors|=bit(color);
                    t.edges.emplace_back(color,fresh(i));
                    if(i) t.edges.emplace_back(fresh(i-1),fresh(i));
                }
                t.edges.emplace_back(fresh(4),fresh(0));
                if (individually(t)) pentagons.push_back(t);
            }
        }
    }
    bool active() const {
        Mask four=0;
        int usedExcess=0;
        for(int v=0;v<seed.h;++v) {
            int degree=count(g.adj[v]);
            if(degree<=4) four|=bit(v);
            else usedExcess+=degree-4;
        }
        if(usedExcess>excessBudget) return false;
        for(auto choices:obligation) if(!(choices&four)) return false;
        return true;
    }
    bool placeFamily(bool pent,int from,int need,int more,int offset) {
        ++calls;
        if(!need) return !pent || placeFamily(false,0,more,0,offset);
        const auto& family=pent?pentagons:triples;
        // Fresh outer arms give a four-edge high-to-high path. Existing
        // paths of length four or twelve prohibit the entire outer pair,
        // and different selected triples must use different pairs.
        std::array<Mask,16> open{};
        if(!pent && need>=2) {
            int groups=0;
            int prevA=-1,prevB=-1;
            for(int i=from;i<int(family.size());++i) {
                const auto& t=family[i];
                if(t.left==prevA && t.right==prevB) continue;
                prevA=t.left; prevB=t.right;
                if(!g.blocksOuter(t.left,t.right)) {
                    open[t.left]|=bit(t.right);
                    ++groups;
                }
            }
            if(groups<need) return false;
        }
        for(int i=from;i+need<=int(family.size());++i) {
            const auto& t=family[i];
            if(!pent && need>=2 && !(open[t.left]&bit(t.right))) continue;
            if(!t.add(g,offset)) continue;
            if(pent) obligation.push_back(t.sponsors);
            bool ok=active() && placeFamily(pent,i+1,need-1,more,offset+t.order);
            if(pent) obligation.pop_back();
            t.undo(g,offset);
            if(ok) return true;
        }
        return false;
    }
    bool placeShort(Mask available,int need,int loss,int fives,int tripleCount,int offset) {
        ++calls;
        if(!need) return placeFamily(true,0,fives,tripleCount,offset);
        if(count(available)<2*need) return false;
        int chosen=-1,best=1+shortPaths.size();
        for(Mask m=available;m;m&=m-1) {
            int v=first(m),num=0;
            for(int j:incident[v]) {
                const auto& t=shortPaths[j];
                int other=t.left^t.right^v;
                if((available&bit(other)) && 2-t.order<=loss) ++num;
            }
            if(num<best) {best=num;chosen=v;}
        }
        Mask rest=available^bit(chosen);
        for(int j:incident[chosen]) {
            const auto& t=shortPaths[j]; int other=t.left^t.right^chosen;
            if(!(rest&bit(other)) || 2-t.order>loss || !t.add(g,offset)) continue;
            obligation.push_back(t.sponsors);
            bool ok=active() && placeShort(rest^bit(other),need-1,loss-2+t.order,
                                           fives,tripleCount,offset+t.order);
            obligation.pop_back(); t.undo(g,offset);
            if(ok) return true;
        }
        return placeShort(rest,need,loss,fives,tripleCount,offset);
    }
    bool feasible(const std::array<int,4>& demand,int n) {
        excessBudget=n-3*seed.h-8;
        auto implies=[](const std::array<int,4>& strong,const std::array<int,4>& weak) {
            auto [k,loss,f,t]=strong;
            auto [l,allowed,g,u]=weak;
            return k>=l && std::min(loss,2*l)<=allowed && f>=g && t+f-g>=u;
        };
        for(const auto& old:cache) {
            if(old.success && old.excess<=excessBudget && implies(old.demand,demand)) return true;
            if(!old.success && old.excess>=excessBudget && implies(demand,old.demand)) return false;
        }
        auto [k,loss,f,p]=demand;
        if(f) makePentagons();
        bool ok=placeShort(bit(seed.e)-1,k,loss,f,p,coreOrder());
        cache.push_back({demand,excessBudget,ok}); return ok;
    }
};
} // namespace

int main(int argc,char**argv) {
    try {
        if(argc!=2) throw std::runtime_error("expected profile or fragments");
        const std::string mode=argv[1];
        std::string line;
        while(std::getline(std::cin,line)) {
            std::istringstream in(line);
            Seed seed(in);
            if(mode=="profile") profile(seed);
            else if(mode=="fragments") {
                Fragments model(seed);
                int orders;
                if(!(in>>orders) || orders<1) throw std::runtime_error("missing orders");
                for(int i=0;i<orders;++i) {
                    int n,requirements;
                    if(!(in>>n>>requirements) || n<41 || n>59 || requirements<1)
                        throw std::runtime_error("invalid order request");
                    int successful=0;
                    auto before=model.calls;
                    for(int j=1;j<=requirements;++j) {
                        std::array<int,4> d{};
                        for(auto& v:d) if(!(in>>v) || v<0) throw std::runtime_error("invalid requirement");
                        if(!successful && model.feasible(d,n)) successful=j;
                    }
                    std::cout<<n<<' '<<requirements<<' '<<successful<<' '<<model.calls-before<<'\n';
                }
                std::cout.flush();
            } else throw std::runtime_error("unknown mode");
            std::string extra;
            if(in>>extra) throw std::runtime_error("unexpected input");
        }
        if(std::cin.bad()) throw std::runtime_error("input failed");
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 2;}
}
