"""Two successive positive trace inequalities and the true slab increments."""
from pathlib import Path
import json

from flint import ctx
from FilmValue144 import tube, outward

ctx.prec=192
source=Path(__file__).with_name('FilmValue144.json')
film=json.loads(source.read_text())['film']
best2=min(row['p_film_1e15'][1] for row in film if row['w']==2)
best3=max(row['p_film_1e15'][0] for row in film if row['w']==3)
lower=3*best3-2*best2
results=[]
for w,n in [(3,6),(4,4)]:
    p,row=tube(w,n,wrap=True,wrap_y=True)
    row['per_spin_1e15']=outward(p/(w*n))
    print(w,n,row['per_spin_1e15'],flush=True)
    results.append(row)
upper=min(row['per_spin_1e15'][1] for row in results)
data={'t':'109/500','precision_bits':192,'slab2_upper_1e15':best2,
      'slab3_lower_1e15':best3,'periodic_both':results,'bulk_interval_1e15':[lower,upper]}
print(data['bulk_interval_1e15'],flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
