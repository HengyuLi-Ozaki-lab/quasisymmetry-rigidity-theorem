import Assembly5

/-! Universal cubic equations on the third jet, with a specified fourth derivative. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

def formalD (z : Pair) (F : Jet → ℝ) (x : Jet) := fderiv ℝ F x (lowRate x,z)
def config (c : Coeff) (r : Remaining) (z : Pair) : Params ℝ Jet :=
  ⟨fun x => k x.1, fun x => j x.1, fun x => tau c x.1,formalD z,c.a,c.b,c.l,
    c.K,r.C₂,r.n₂,c.p,r.m₂,r.f₃,r.m₃,r.f₄⟩

def quadratic (c : Coeff) : Position ℝ Jet 2 :=
  ⟨fun a x => pos_t c x.1 a,fun a x => pos_u c x.1 a,
    fun x => middle c x.1,fun a x => pos_v c x.1 a⟩

variable (c : Coeff) (r : Remaining) (z : Pair)
def raw := (completeLayers (config c r z)).three (quadratic c)
def cf := frame (config c r z)
def cp := solve (cf c r z) (raw c r z)
def cg (x : Jet) :=
  let p := cp c r z
  algebraic (cf c r z) (raw c r z) x -
    dwCoeff (k x.1) (j x.1) (d x.1) (e x.1) (p.t 1 x) (p.t 2 x) (p.t 3 x)
def cy (x : Jet) :=
  let p := cp c r z
  endRow (cf c r z) (raw c r z) p x -
    dwPos (k x.1) (j x.1) (d x.1) (e x.1) (p.v 1 x) (p.u 3 x) (p.v 2 x)
end QSR.Integration.Ord.Lead
