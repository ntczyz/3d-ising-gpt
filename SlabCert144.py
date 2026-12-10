"""Propose weights only. Real integer-space walks/inequalities are independently compiled in Lean."""
from pathlib import Path
import numpy as np
from SlabWalk144 import automaton


def generate(width, path):
    memory = 7
    matrix, states = automaton(width,memory)
    weights = np.ones(len(states))
    for _ in range(180):
        weights = matrix@weights
        weights /= max(weights)
    q = np.maximum(1,np.ceil(10**7*weights).astype(np.int64))
    image = matrix@q
    cap = max((10000*image+q-1)//q)
    def index(z,dirs):
        for d in dirs:
            z = 6*z+d
        return z
    path.write_text("".join(f"{index(z,dirs):06x}{int(w):06x}" for (z,dirs),w in zip(states,q)),
                    encoding="ascii")
    print(width,len(states),min(q),max(q),cap)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    generate(7,root/"SlabCert144-weights.hex")
    generate(6,root/"SlabCert144-six.hex")
