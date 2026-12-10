"""Draw integer-coordinate tree witnesses with no schematic rerouting of bonds."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib import font_manager
from MultiScale143 import complete,edgeset,quadrants


def draw():
    for f in ("Microsoft YaHei","SimHei","Noto Sans CJK SC"):
        if any(v.name==f for v in font_manager.fontManager.ttflist):
            plt.rcParams["font.sans-serif"]=[f]
            break
    plt.rcParams["axes.unicode_minus"]=False
    fig,axes=plt.subplots(1,2,figsize=(9,4.3),constrained_layout=True)
    def lines(ax,edges,color,width):
        ax.add_collection(LineCollection(sorted(edges),colors=color,linewidths=width,
                                            capstyle="round"))
    def panel(ax,title):
        ax.set_title(title,loc="left",fontsize=12,pad=12)
        ax.set_aspect("equal")
        ax.axis("off")
    ax=axes[0]
    panel(ax,"四个子方块在中心用三条格边连接")
    all_edges=quadrants(3,0,0)
    children=set().union(*(quadrants(2,x,y) for x in (0,4) for y in (0,4)))
    ax.axvline(3.5,color="#c6cbd0",linewidth=1,linestyle=":")
    ax.axhline(3.5,color="#c6cbd0",linewidth=1,linestyle=":")
    lines(ax,children,"#246a82",2)
    lines(ax,all_edges-children,"#c95127",4)
    ax.scatter(*zip(*[(x,y) for x in range(8) for y in range(8)]),s=13,color="#253b46",zorder=3)
    ax.set(xlim=(-.5,7.5),ylim=(-.5,7.5))
    ax=axes[1]
    panel(ax,"添叶后的局部，每个蓝点恰有三条选中边")
    adj,_,_=complete(2)
    cx,cy=7.5,7.5
    coords={p for p in adj if abs(p[0]-cx)<=9 and abs(p[1]-cy)<=9}
    selected={edgeset(p,q) for p in coords for q in adj[p] if q in coords}
    trunks={e for e in selected if all(len(adj[p])==3 for p in e)}
    lines(ax,trunks,"#246a82",2)
    lines(ax,selected-trunks,"#c95127",1.6)
    for kind,col in ((1,"#c95127"),(3,"#246a82")):
        pts=[p for p in coords if len(adj[p])==kind]
        if pts:
            ax.scatter(*zip(*pts),s=11,color=col,zorder=3)
    ax.set(xlim=(cx-8.45,cx+8.45),ylim=(cy-8.45,cy+8.45))
    fig.savefig(Path(__file__).with_name("MultiScale143.png"),dpi=170,facecolor="white")
    plt.close(fig)


if __name__=="__main__":
    draw()
