"""Exhaust all C4,C8,C16-free prefixes of a width-five vertex ordering."""
from itertools import combinations


def canonical_form(adj, frontier):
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
            active_bits = sum(1<<j for j,v in enumerate(ordered) if v in frontier)
            rows = tuple(sum(1<<colors[v] for v in adj[s]) for s in ordered)
            return active_bits,rows
        _,color = min((len(vs),c) for c,vs in groups.items() if len(vs)>1)
        choices = []
        for v in groups[color]:
            new = list(colors)
            new[v] = max(colors)+1
            choices.append(encode(tuple(new)))
        return min(choices)

    return encode(tuple(int(v in frontier) for v in range(n)))


def forbidden_pair(adj, source, target):
    def dfs(v,seen):
        if v == target:
            return len(seen)-1 in (2,6,14)
        if len(seen) >= 15:
            return False
        return any(dfs(w,seen|{w}) for w in adj[v] if w not in seen)
    return dfs(source,{source})


def extend(adj,frontier):
    n = len(adj)
    incompatible = [(u,v) for u,v in combinations(frontier,2)
                    if forbidden_pair(adj,u,v)]
    for size in range(len(frontier)+1):
        for neighbors in combinations(frontier,size):
            if any(u in neighbors and v in neighbors for u,v in incompatible):
                continue
            graph = [set(row) for row in adj] + [set(neighbors)]
            for v in neighbors:
                graph[v].add(n)
            boundary = frontier+(n,)
            required = tuple(v for v in boundary if len(graph[v])<3)
            optional = tuple(v for v in boundary if len(graph[v])>=3)
            max_optional = min(5-len(required),len(optional))
            for count in range(max_optional+1):
                for selected in combinations(optional,count):
                    keep = required+selected
                    assert keep, 'found a complete nonempty graph of minimum degree three'
                    yield graph,keep


if __name__ == '__main__':
    layer = [([],())]
    counts = []
    while layer:
        assert len(counts) < 36
        counts.append(len(layer))
        next_layer = {}
        for graph,frontier in layer:
            for extension,keep in extend(graph,frontier):
                key = canonical_form(extension,keep)
                next_layer.setdefault(key,(extension,keep))
        layer = list(next_layer.values())
    counts.append(0)
    assert counts == [1, 1, 2, 4, 10, 27, 41, 80, 200, 521, 1070, 1668, 2140, 2634, 3524, 5314, 8527, 12980, 16716, 17222, 14225, 9759, 5951, 3724, 3038, 3047, 2797, 2082, 1245, 582, 208, 86, 67, 47, 20, 4, 0]
    print('width-five admissible prefix classes:', counts)
