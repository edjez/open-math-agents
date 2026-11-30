"""Verify the C4/C8/C16 obstruction for graphs of treewidth at most three."""
from itertools import combinations, permutations
from pathlib import Path


def canonical_form(adj, initial_colors):
    """Encode the whole graph and its frontier up to relabeling."""
    n = len(adj)

    def refine(colors):
        while True:
            keys = [(colors[i],tuple(sorted(colors[v] for v in adj[i])))
                    for i in range(n)]
            palette = {key:j for j,key in enumerate(sorted(set(keys)))}
            new = tuple(palette[key] for key in keys)
            if new == colors:
                return colors
            colors = new

    def encode(colors):
        colors = refine(colors)
        groups = {}
        for i,color in enumerate(colors):
            groups.setdefault(color,[]).append(i)
        if len(groups) == n:
            ordered = sorted(range(n),key=colors.__getitem__)
            rows = tuple(sum(1<<colors[v] for v in adj[s]) for s in ordered)
            return tuple(initial_colors[v] for v in ordered),rows
        _,color = min((len(vs),c) for c,vs in groups.items() if len(vs)>1)
        choices = []
        for v in groups[color]:
            new = list(colors)
            new[v] = max(colors)+1
            choices.append(encode(tuple(new)))
        return min(choices)

    return encode(initial_colors)


def has_forbidden_cycle(graph,sizes=(4,8,16)):
    for size in sizes:
        if size>len(graph):
            continue
        for root,row in enumerate(graph):
            def visit(vertex,used):
                if len(used)==size:
                    return root in graph[vertex]
                return any(visit(v,used|{v}) for v in graph[vertex]
                           if v>root and v not in used)
            if any(visit(v,{root,v}) for v in row if v>root):
                return True
    return False


def glue(assembly,fragment,face):
    """Identify the three boundary vertices with their targets on a face."""
    base_order = len(assembly)
    graph = [set(ns) for ns in assembly]+[set() for _ in fragment[3:]]
    def image(v):
        return face[v] if v<3 else base_order+v-3
    for u,neighbors in enumerate(fragment):
        for v in neighbors:
            if u<v:
                i,j = image(u),image(v)
                assert i!=j and j not in graph[i]
                graph[i].add(j)
                graph[j].add(i)
    return graph


def add_new(graph,assembly,seen,catalogue):
    # Color 1 marks interchangeable terminals. Only the assembly's center
    # has color 2. Forgotten interior vertices all have color 0.
    colors = (1,1,1)+(2,)*assembly+(0,)*(len(graph)-3-assembly)
    encoded = canonical_form(graph,colors)
    if encoded not in seen:
        seen.add(encoded)
        catalogue.append(graph)


def exhaust():
    assemblies,fragments = [],[]
    assembly_keys,fragment_keys = set(),set()
    for degree in range(4):
        graph = [set() for _ in range(4)]
        for i in range(degree):
            graph[i].add(3)
            graph[3].add(i)
        add_new(graph,True,assembly_keys,assemblies)

    old_assemblies = old_fragments = 0
    while old_assemblies<len(assemblies) or old_fragments<len(fragments):
        n_assemblies,n_fragments = len(assemblies),len(fragments)
        for graph in assemblies[old_assemblies:n_assemblies]:
            if len(graph[3])>=3:
                assert sum(bool(graph[i]) for i in range(3))>=2
                add_new(graph,False,fragment_keys,fragments)
        # Every ordered pair is tried after its later member appears.
        for i,assembly in enumerate(assemblies[:n_assemblies]):
            first_fragment = old_fragments if i<old_assemblies else 0
            for fragment in fragments[first_fragment:n_fragments]:
                for face in permutations(range(4),3):
                    if 3 not in face or not fragment[face.index(3)]:
                        continue
                    graph = glue(assembly,fragment,face)
                    if not has_forbidden_cycle(graph):
                        add_new(graph,True,assembly_keys,assemblies)
        old_assemblies,old_fragments = n_assemblies,n_fragments
    return assemblies,fragments


def sharp_example():
    graph = [set() for _ in range(37)]
    for line in Path(__file__).with_name('treewidth3-sharp.edges').read_text().splitlines():
        x,y = map(int,line.split())
        assert x<y and y not in graph[x]
        graph[x].add(y)
        graph[y].add(x)
    assert min(map(len,graph))>=3
    assert not has_forbidden_cycle(graph,(4,8)) and has_forbidden_cycle(graph,(16,))
    order = [4,5,6,8,7,1,9,10,11,13,15,12,14,3,18,19,20,21,23,17,2,22,
             24,25,26,27,28,30,0,33,29,16,31,32,34,35,36]
    assert sorted(order)==list(range(len(graph)))
    for x in order:
        assert len(graph[x])<=3
        for y,z in combinations(graph[x],2):
            graph[y].add(z)
            graph[z].add(y)
        for y in graph[x]:
            graph[y].remove(x)
        graph[x].clear()
    print('37-vertex graph has elimination width at most three and smallest dyadic cycle 16')


if __name__=='__main__':
    assemblies,fragments = exhaust()
    result = len(assemblies),len(fragments),max(map(len,assemblies))
    assert result==(98,18,19)
    print('assemblies, fragments, maximum assembly order:',result)
    print('maximum fragment order:',max(map(len,fragments)))
    print('smallest boundary support:',min(sum(bool(g[i]) for i in range(3)) for g in fragments))
    sharp_example()
