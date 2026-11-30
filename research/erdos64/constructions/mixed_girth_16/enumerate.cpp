// Each output row describes a simple base cycle by its omitted port at every visit.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;

struct Enumerator {
    vector<array<int,3>> adj;
    vector<bool> used;
    vector<int> path;
    vector<long> counts;
    ostream &out;
    int limit;

    void visit(int root, int at) {
        for (int next : adj[at]) {
            const int size = path.size();
            if (next == root && size >= 3 && path[1] < at) {
                ++counts[size];
                for (int i=0; i<size; ++i) {
                    int v=path[i], before=path[(i+size-1)%size], after=path[(i+1)%size];
                    int port=0;
                    while (adj[v][port]==before || adj[v][port]==after) ++port;
                    out << 3*v+port << (i+1==size ? '\n' : ' ');
                }
            } else if (next>root && !used[next] && size<limit) {
                used[next]=true;
                path.push_back(next);
                visit(root,next);
                path.pop_back();
                used[next]=false;
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    ifstream input(argv[1]);
    ofstream output(argv[2]);
    int size=0, limit=stoi(argv[3]);
    if (!(input>>size) || size<4 || !output || limit<3) return 2;
    Enumerator e{vector<array<int,3>>(size),vector<bool>(size),{},vector<long>(limit+1),output,limit};
    for (auto &row:e.adj) {
        for (int &v:row) if (!(input>>v) || v<0 || v>=size) return 2;
        if (!(row[0]<row[1] && row[1]<row[2])) return 2;
    }
    for (int v=0;v<size;++v) {
        e.used[v]=true;
        e.path={v};
        e.visit(v,v);
        e.used[v]=false;
    }
    for (int i=3;i<=limit;++i) if(e.counts[i]) cout<<i<<' '<<e.counts[i]<<'\n';
    return output?0:1;
}
