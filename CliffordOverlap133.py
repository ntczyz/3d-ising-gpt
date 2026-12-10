"""Integer-only independent check of a Hasse-free Clifford vacuum overlap.

At x=i each undivided bond gate has squared norm factor 2. We keep Gaussian
integer amplitudes and account for this factor in the final integer comparison.
"""

from collections import Counter


def binary_rank(columns):
    pivots = {}
    for v in columns:
        while v:
            k = v.bit_length() - 1
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def check(h, w, depth):
    size = h*w
    edges = [(i, j) for i in range(size) for j in range(i+1, size)
             if abs(i//w-j//w)+abs(i%w-j%w) == 1]
    flips = [(1 << i) | (1 << j) for i, j in edges]
    amp = [(1, 0)] + [(0, 0)]*((1 << size)-1)
    generators = [(0, 1 << v) for v in range(size)]
    for n in range(1, depth+1):
        for f in flips:
            amp = [(re-amp[s^f][1], im+amp[s^f][0])
                   for s, (re, im) in enumerate(amp)]
        for s in range(len(amp)):
            re, im = amp[s]
            amp[s] = ((re, im), (-im, re), (-re, -im), (im, -re))[s.bit_count() % 4]
        new = []
        for a,b in generators:
            for f in flips:
                if (b&f).bit_count() % 2:
                    a ^= f
            new.append((a, b^a))
        generators = new
        r = binary_rank(a for a,b in generators)
        norm = 1 << (n*len(edges))
        histogram = Counter(re*re+im*im for re,im in amp if re or im)
        assert histogram == {norm // (1 << r): 1 << r}
        overlap_num = sum(x*x for x in amp[0])
        assert overlap_num * (1 << r) <= norm
        if n < w:
            assert r >= h*(w-n)
        print(h, w, n, r, overlap_num, norm)


if __name__ == "__main__":
    for height,width in ((1,5),(2,2),(2,3),(2,5),(3,4)):
        check(height,width,width+1)
