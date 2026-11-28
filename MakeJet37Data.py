from pathlib import Path
from Jet37 import families
def render(a):
    l,steps,_=a
    return ' '.join(map(str,[l]+[t for pair in steps for t in pair]))
out='\n'.join(f'{c} {d}|{render(a)}|{render(b)}' for c,d,a,b in families())
Path('Jet37Families.dat').write_text(out,encoding='ascii')
