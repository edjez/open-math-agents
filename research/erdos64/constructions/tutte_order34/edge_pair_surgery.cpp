#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <vector>

using Graph = std::vector<std::vector<int>>;
using Edge = std::pair<int,int>;

void remove_edge(Graph& graph, int a, int b) {
    auto position=std::find(graph[a].begin(),graph[a].end(),b);
    if(position==graph[a].end()) throw std::runtime_error("missing edge");
    graph[a].erase(position);
}

bool path_length(const Graph& graph, int source, int target, int length) {
    const auto n=graph.size();
    std::vector<int> dist(n,n+1);
    std::vector<int> q{target};
    dist[target]=0;
    for(size_t i=0;i<q.size();++i){
        const int v=q[i];
        for(int w:graph[v]){
            if((v==target && w==source) || dist[w]<=dist[v]+1) continue;
            dist[w]=dist[v]+1;
            q.push_back(w);
        }
    }
    std::vector<unsigned char> used(n,false);
    used[source]=true;
    const auto search=[&](auto&& self,int at,int remaining)->bool{
        if(dist[at]>remaining) return false;
        if(at==target) return remaining==0;
        for(const int w:graph[at]){
            if(used[w] || (at==source && w==target)) continue;
            used[w]=true;
            if(self(self,w,remaining-1)) return true;
            used[w]=false;
        }
        return false;
    };
    return search(search,source,length);
}

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    std::ifstream in(argv[1]);
    int order,count;
    if(!(in>>order>>count)) return 2;
    Graph graph(order);
    std::vector<Edge> crossing;
    for(int i=0;i<count;++i) {
        int a,b,hit;
        if(!(in>>a>>b>>hit)) return 2;
        graph[a].push_back(b);
        graph[b].push_back(a);
        if(hit) crossing.emplace_back(a,b);
    }
    for(const auto& row:graph) if(row.size()!=3) throw std::runtime_error("noncubic input");
    const std::array<std::array<int,4>,3> pairings{
        std::array<int,4>{0,1,2,3},{0,2,1,3},{0,3,1,2}
    };
    std::array<int,33> counts{};
    for(auto [a,b]:crossing){
        auto stem=graph;
        std::vector<int> ends;
        for(int x:graph[a]) if(x!=b) { ends.push_back(x); remove_edge(stem,x,a); }
        for(int x:graph[b]) if(x!=a) { ends.push_back(x); remove_edge(stem,x,b); }
        stem[a].clear();
        stem[b].clear();
        for(const auto& match:pairings){
            auto current=stem;
            std::array<Edge,2> new_edges{
                Edge(ends[match[0]],ends[match[1]]),Edge(ends[match[2]],ends[match[3]])
            };
            bool simple=true;
            for(auto [x,y]:new_edges){
                if(x==y || std::find(current[x].begin(),current[x].end(),y)!=current[x].end()){
                    simple=false;
                    break;
                }
                current[x].push_back(y);
                current[y].push_back(x);
            }
            if(!simple){ ++counts[0]; continue; }
            int bad=0;
            for(int d:{4,8,16,32}){
                if(path_length(current,new_edges[0].first,new_edges[0].second,d-1) ||
                   path_length(current,new_edges[1].first,new_edges[1].second,d-1)){
                    bad=d;
                    break;
                }
            }
            if(bad){ ++counts[bad]; continue; }
            std::ofstream witness(argv[2]);
            std::vector<int> label(order,-1);
            int vertices=0;
            for(int i=0;i<order;++i) if(i!=a && i!=b) label[i]=vertices++;
            witness<<vertices<<' '<<3*vertices/2<<'\n';
            for(int u=0;u<order;++u)
                for(int v:current[u]) if(u<v) witness<<label[u]<<' '<<label[v]<<'\n';
            std::cout<<"WITNESS "<<a<<' '<<b<<' '<<vertices<<'\n';
            return 0;
        }
    }
    std::cout<<crossing.size()<<" crossing edges, "<<crossing.size()*3<<" pairings\n";
    for(int d:{0,4,8,16,32}) std::cout<<d<<' '<<counts[d]<<'\n';
}
