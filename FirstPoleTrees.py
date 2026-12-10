"""Enumerate translated all-odd square-grid trees, keeping all trees on each support."""
from collections import Counter, defaultdict
from itertools import combinations


def translate(points, anchor):
    return tuple(sorted((x-anchor[0], y-anchor[1]) for x, y in points))


def next_level(trees):
    expanded = set()
    for tree in trees:
        degrees = Counter(v for edge in tree for v in edge)
        for (x,y), d in degrees.items():
            if d != 1:
                continue
            neighbors = ((x+1,y),(x-1,y),(x,y+1),(x,y-1))
            for a,b in combinations([p for p in neighbors if p not in degrees],2):
                anchor = min(*degrees, a, b)
                expanded.add(tuple(sorted(translate(edge,anchor) for edge in
                                     (*tree, ((x,y),a), ((x,y),b)))))
    return expanded


if __name__ == "__main__":
    trees = {(((0,0),(1,0)),), (((0,0),(0,1)),)}
    for r in range(2,6):
        trees = next_level(trees)
        classes = defaultdict(list)
        for tree in trees:
            classes[frozenset(p for edge in tree for p in edge)].append(tree)
        print(r, len(trees), len(classes), Counter(map(len,classes.values())),
              sum(len(v)**2 for v in classes.values()))
        if r == 5:
            profiles = Counter()
            for group in classes.values():
                shapes = []
                for tree in group:
                    degrees = Counter(p for edge in tree for p in edge)
                    internal = Counter(p for edge in tree if all(degrees[v] == 3 for v in edge)
                                       for p in edge)
                    shapes.append("fork" if max(internal.values()) == 3 else "path")
                profiles[tuple(sorted(shapes))] += 1
            print(profiles)
            assert profiles == {("path",): 328, ("fork",): 28, ("path", "path"): 8}
