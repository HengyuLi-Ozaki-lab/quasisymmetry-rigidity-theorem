"""Generate the manuscript's vector figures from the checked CSV data.

Optional dependency: matplotlib. Running the verification never changes the files.
"""
import argparse
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator
from paths import HERE, DATA

# Blue solid lines identify the selected direction or shaped case.
# Dashes and symbols retain the distinction in monochrome.
INK, BLUE, RED, GRAY = "#171717", "#144E9A", "#BD2828", "#616161"
DARK, LIGHT, PALE = "#101010", "#CDCDCD", "#F0F0F0"
mpl.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix",
    "font.size": 10.3, "axes.labelsize": 10.7, "axes.titlesize": 10.6,
    "lines.linewidth": 1.6, "axes.linewidth": .65, "axes.labelcolor": DARK,
    "text.color": DARK, "axes.edgecolor": INK, "axes.axisbelow": True,
    "xtick.color": DARK, "ytick.color": DARK, "xtick.major.size": 3, "ytick.major.size": 3,
    "xtick.major.width": .65, "ytick.major.width": .65, "xtick.major.pad": 3,
    "legend.frameon": False, "legend.fontsize": 9.1, "legend.handletextpad": .45,
    "legend.handlelength": 1.8, "legend.borderaxespad": .3, "legend.labelspacing": .28,
    "pdf.fonttype": 42, "ps.fonttype": 42, "pdf.compression": 9, "axes.unicode_minus": True,
    "axes.spines.top": False, "axes.spines.right": False, "lines.dash_capstyle": "round",
    "lines.solid_capstyle": "round", "path.simplify": False,
})


def values(kind):
    return np.loadtxt(DATA/"figures"/f"{kind}.csv", delimiter=",", skiprows=1).T


def panels(left, right, height=2.65, top=.85, bottom=.204):
    f, axs = plt.subplots(1, 2, figsize=(7.04, height))
    f.subplots_adjust(left=.088, right=.98, bottom=bottom, top=top, wspace=.345)
    for a, name in zip(axs, ("(a)  "+left, "(b)  "+right), strict=True):
        a.set_title(name, loc="left", pad=8, fontweight="bold")
        a.grid(axis="y", color=LIGHT, linewidth=.48, alpha=.72)
    return f, *axs


def profiles(a):
    a.axvspan(.08, .30, color=PALE, linewidth=0, zorder=-1)
    a.axvline(.30, color="#868686", lw=.7, ls=(0, (3, 3)))
    a.set_yscale("log")
    a.set_xlim(.02, .98)
    a.set_xlabel(r"Flux radius  $\rho$")
    a.set_ylabel(r"Nonaxisymmetric $B$  (mT rms)")
    a.set_xticks([.1, .3, .5, .7, .9])
    a.set_yticks([.3, 1, 3, 10, 30], labels=["0.3", "1", "3", "10", "30"])
    a.yaxis.set_minor_locator(NullLocator())


def radial(a, r, y, color, marker, label, ls="-"):
    return a.plot(r, y, color=color, ls=ls, label=label, marker=marker, lw=1.35,
                  markersize=3.35, markerfacecolor="white", markeredgewidth=.9)[0]


def local():
    f, a, b = panels("One toroidal period", "Minimum in the cubic model")
    p, r, zm, zp = values("axis")
    a.axhline(0, color="#909090", lw=.65)
    a.plot(p, r, color=INK, ls=(0,(6,2,1,2)), lw=1.4, label=r"$\Delta R$ (both)")
    a.plot(p, zm, color=BLUE, lw=1.65, label=r"$\Delta Z_-$")
    a.plot(p, zp, color=RED, lw=1.5, ls=(0,(4,2)), label=r"$\Delta Z_+$")
    a.set(xlim=(0,120), ylim=(-9.5,13.8), ylabel="Axis displacement  (mm)",
          xlabel=r"Geometric toroidal angle  $\phi$  (deg)")
    a.set_xticks([0, 30, 60, 90, 120])
    a.set_yticks([-8, -4, 0, 4, 8])
    a.legend(loc="upper center", ncol=3, columnspacing=.85, handlelength=1.4,
             borderaxespad=.05)
    r, v, w = values("local")
    b.loglog(r, v, color=BLUE)
    b.loglog(r, w, color=RED, ls=(0, (4, 2)))
    b.set(ylim=(4e-7,.37), xlim=(.0048,.134), ylabel=r"Minimum RMS  $E_R^\star/A$",
          xlabel=r"Tube radius  $R$")
    b.set_xticks([.005, .01, .02, .05, .10], labels=["0.005", "0.01", "0.02", "0.05", "0.1"])
    b.set_yticks([1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1])
    b.yaxis.set_minor_locator(NullLocator())
    b.xaxis.set_minor_locator(NullLocator())
    b.text(.0063, .0031, r"$\mathbf{a}_+$    $\propto R^2$", color=RED, fontsize=11.5, bbox={"fc":"white","ec":"none","pad":.35})
    b.text(.033, 1.8e-5, r"$\mathbf{a}_-$    $\propto R^3$", color=BLUE, fontsize=11.5)
    return f


def region():
    f, a, b = panels("Linear feasibility", "Finite equilibria, 301 radial nodes", 2.74)
    u, v = values("region")
    a.axhline(0, color="#909090", lw=.65)
    a.axvline(0, color="#909090", lw=.65)
    a.fill(u, v, color="#DCE6F5", edgecolor=BLUE, lw=1.25, zorder=1.5)
    a.set_aspect("equal", adjustable="box")
    a.set(xlim=(-10.5, 10.5), ylim=(-8,8), xlabel=r"Radial amplitude  $a_R$  (mm)",
          ylabel=r"Vertical amplitude  $a_Z$  (mm)")
    a.set_xticks([-10, -5, 0, 5, 10])
    a.set_yticks([-8, -4, 0, 4, 8])
    theta, r, zm, zp = values("axis")
    for z, color, style, offset, mark, label in [
        (min(zm),BLUE,"-",(.2, 3.05),"o",r"$\mathbf{a}_-$"),
        (max(zp),RED,(0,(4,2)),(-1.8, .3),"^",r"$\mathbf{a}_+$")]:
        a.plot([0,r[0]], [0,z], color=color, ls=style, lw=1.45, zorder=3)
        a.plot(r[0], z, marker=mark, color=color, markeredgecolor="white",
               markeredgewidth=.65, ms=6.0, zorder=4)
        a.text(r[0]+offset[0], z+offset[1], label, ha="center", color=color, fontsize=11.8)
    a.annotate("Feasible", xy=(-4,3), xytext=(-9.8,-2.3), color=BLUE,
               arrowprops={"arrowstyle":"-", "lw":.7, "color":BLUE}, va="top", fontsize=9.8)
    profiles(b)
    r, neg, first, second = values("field301")
    radial(b,r,neg,BLUE,"o",r"$\mathbf{a}_-$, joint design")
    radial(b,r,first,RED,"^",r"$\mathbf{a}_+$, core first",(0,(4,2)))
    radial(b,r,second,INK,"s",r"$\mathbf{a}_+$, outer first",(0,(2,2)))
    b.set_ylim(.2,69)
    b.legend(loc="lower right", borderaxespad=.08, labelspacing=.2, frameon=True, edgecolor="none", facecolor="white", framealpha=.94)
    return f


def tradeoff():
    f, a, b = panels("Field strength", "Toroidal current density", 2.9, top=.80, bottom=.18)
    profiles(a)
    r, u, v, w = values("field801")
    lines = [radial(a, r, u, INK, "D", "Translations only", (0,(5,2))),
             radial(a, r, v, BLUE, "o", "Shaped"),
             radial(a, r, w, RED, "s", "With a current constraint", (0,(1.4,1.9)))]
    a.set_ylim(.2,42)
    r, u, v, w = values("current801")
    b.plot(r,u,color=INK,ls=(0,(5,2)),lw=1.15)
    b.plot(r,v,color=BLUE,lw=1.3)
    b.plot(r,w,color=RED,ls=(0,(1.4,1.9)),lw=1.24)
    b.set(xlim=(.29,.97), ylim=(-.8,42), xlabel=r"Flux radius  $\rho$",
          ylabel=r"Nonaxisymmetric $J_\phi$  (kA m$^{-2}$ rms)")
    b.set_xticks([.3,.45,.6,.75,.9], labels=["0.3","0.45","0.6","0.75","0.9"])
    b.set_yticks([0,10,20,30,40])
    f.legend(lines, [l.get_label() for l in lines], loc="upper center", ncol=3, columnspacing=2,
             bbox_to_anchor=(.53, 1.009), fontsize=9.8)
    return f


def sampling():
    f, a, b = panels("Signed spectrum", "Analytic norm ratio", 2.85)
    r, *ys = values("signals")
    f.subplots_adjust(left=.105, wspace=.37)
    a.axvspan(.08, .30, color=PALE, lw=0)
    a.axvline(.06, color=GRAY, lw=.7, ls="--")
    for y, c, m, ls, lab in zip(ys,[INK, RED, BLUE, GRAY],["o", "^", "s", "D"],
                             ["-", (0,(4,2)), (0,(6,2,1,2)), (0,(1.4,1.9))],
                             [r"$m=0$", r"$1c$", r"$2c$", r"$3c$"], strict=True):
        radial(a, r, y, c, m, lab, ls)
    a.set(xlim=(.05,.31), ylim=(-620,1380), xlabel=r"Flux radius  $\rho$",
          ylabel=r"Cosine coefficient  ($\mu$T)")
    a.set_yticks([-500,0,500,1000])
    a.set_xticks([.06, .1, .15, .2, .25, .30])
    a.legend(loc="upper left", bbox_to_anchor=(.065,1), ncol=2, columnspacing=.85)
    lam, *vs = values("anchor")
    b.axhline(1, color=INK, lw=1.)
    for j,y,c,m in zip(range(3),np.asarray(vs).T,[INK, BLUE, RED],["D","o","^"],strict=True):
        b.scatter(np.arange(4)+.12*(j-1),y,marker=m,s=22,edgecolors=c,
                  facecolors=c if j==1 else "white", linewidth=1.1, label=rf"$\lambda={lam[j]:g}$",
                  zorder=3)
    b.set_yscale("log")
    b.set_ylim(.072,330)
    b.set_yticks([.1,1,10,100], labels=["0.1","1","10","100"])
    b.set_xticks(range(4), labels=["None","0.04","0.06","Both"])
    b.set_xlim(-.45,3.45)
    b.set_xlabel(r"Additional inner radius  $\rho$")
    b.set_ylabel(r"Zero core / signed fit,  $Z_\lambda/F_\lambda$")
    b.yaxis.set_minor_locator(NullLocator())
    b.legend(loc="upper center", ncol=3, columnspacing=.65, handlelength=.85)
    return f


def draw(dest):
    dest.mkdir(exist_ok=True, parents=True)
    for fun in (local, region, tradeoff, sampling):
        f = fun()
        path = dest/(fun.__name__+".pdf")
        f.savefig(path, metadata={"CreationDate": None, "ModDate": None,
                                  "Author":"Li Hengyu", "Title":fun.__name__.title()})
        plt.close(f)
        print(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=HERE/"paper/figures")
    draw(parser.parse_args().out)
