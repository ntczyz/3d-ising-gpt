"""Write only state labels and budgets. No edges are exported by this generator."""
from pathlib import Path
from LocalFeedback35 import build, families


def seq(values):
    return '['+','.join(map(str,values))+']'


def colour(state):
    dense,*sparse=state
    entries=[(*dense,0),*sparse]
    return seq(f'({i},{n},{d})' for i,n,d in entries)


def spec(s):
    return f'({s[0]},{seq(f"({n},{d})" for n,d in s[1])})'


def tally():
    lines=['namespace JetLabels35',
           'abbrev Colour := List (Nat × Nat × Int)',
           'abbrev Spec := Nat × List (Nat × Int)',
           'structure Labels where',
           '  specA : Spec',
           '  specB : Spec',
           '  states : Array (Colour × Colour)',
           '  deriving Inhabited']
    for i,(_,a,b) in enumerate(families()):
        _,_,states=build(a,b,with_states=True)
        lines.append(f'def labels{i} : Labels := ⟨{spec(a)},{spec(b)},#[')
        lines.append(',\n'.join('  ('+colour(r)+','+colour(s)+')' for r,s in states))
        lines.append(']⟩')
    lines.append('def all : List Labels := ['+','.join('labels'+str(i) for i in range(10))+']')
    lines.append('end JetLabels35')
    Path(__file__).with_name('JetLabels35.lean').write_text('\n'.join(lines)+'\n',encoding='utf8')
if __name__=='__main__':
    tally()
