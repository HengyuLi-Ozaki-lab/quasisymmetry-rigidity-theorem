import AxJump

/-! The scalar cubic row is affine in the four tangential coefficients
and the three active longitudinal coefficients at a fixed lower jet. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged

def gEval (k j d e a b t0 t1 t2 t3 l1 l2 l3 v1 v2 : ℝ) :=
  (-(k^2)/2*v1+k^2*j*v2) +
    cov k j ((l1+(b*2*t2-a*3*t0))/2)
      ((l2+(b*3*t3-a*2*t1))/2) ((l3-a*t2)/2) -
    dwCoeff k j d e t1 t2 t3

theorem eval_row {ι : Type} (f : Frame ℝ ι) (g : Lower ℝ ι 3) (s : ι) (d e : ℝ) :
    let p := solve f g
    algebraic f g s - dwCoeff (f.k s) (f.S s) d e (p.t 1 s) (p.t 2 s) (p.t 3 s) =
    gEval (f.k s) (f.S s) d e f.a f.b
      (p.t 0 s) (p.t 1 s) (p.t 2 s) (p.t 3 s)
      (g.lng 1 s) (g.lng 2 s) (g.lng 3 s) (g.vol 1 s) (g.vol 2 s) := by
  norm_num [algebraic,left,spin,atY,gEval,show (3:Fin 4).val = 3 from rfl,
    show (3:Fin 4) ≠ 0 by decide,←sub_eq_add_neg]
  rfl

theorem eval_cg (c : Coeff) (r : Remaining) (x : Jet) :
    let p := cp c r 0
    let g := raw c r 0
    cg c r 0 x = gEval (k x.1) (j x.1) (d x.1) (e x.1) c.a c.b
      (p.t 0 x) (p.t 1 x) (p.t 2 x) (p.t 3 x)
      (g.lng 1 x) (g.lng 2 x) (g.lng 3 x) (g.vol 1 x) (g.vol 2 x) :=
  eval_row (cf c r 0) (raw c r 0) x (d x.1) (e x.1)

theorem eval_add (c : Coeff) (y : Low) (z : Pair)
    (t0 t1 t2 t3 l1 l2 l3 v1 v2 : ℝ) :
    gEval (k y) (j y) (d y) (e y) c.a c.b
      (t0+T c y z 0) (t1+T c y z 1) (t2+T c y z 2) (t3+T c y z 3)
      (l1+L c y z 0) (l2+L c y z 1) (l3+L c y z 2) v1 v2 =
    gEval (k y) (j y) (d y) (e y) c.a c.b t0 t1 t2 t3 l1 l2 l3 v1 v2 + dg3 c y z := by
  rw [show T c y z 2 = T2 y z from rfl, show T c y z 3 = T3 y z from rfl,
    show L c y z 2 = L3 c y z from rfl]
  norm_num [T,L,gEval,dg3,cov,dwCoeff]
  ring

theorem cg_bump (c : Coeff) (r : Remaining) (x : Jet) (z : Pair)
    (ht : ∀ i, (cp c r 0).t i (bump x z) = (cp c r 0).t i x + T c x.1 z i)
    (hl : ∀ i : Fin 3, (raw c r 0).lng i.succ (bump x z) =
      (raw c r 0).lng i.succ x + L c x.1 z i)
    (hv : ∀ i, (raw c r 0).vol i (bump x z) = (raw c r 0).vol i x) :
    cg c r 0 (bump x z) = cg c r 0 x + dg3 c x.1 z := by
  have h1 : (raw c r 0).lng 1 (bump x z) = (raw c r 0).lng 1 x + L c x.1 z 0 := hl 0
  have h2 : (raw c r 0).lng 2 (bump x z) = (raw c r 0).lng 2 x + L c x.1 z 1 := hl 1
  have h3 : (raw c r 0).lng 3 (bump x z) = (raw c r 0).lng 3 x + L c x.1 z 2 := hl 2
  rw [eval_cg,eval_cg,ht,ht,ht,ht,h1,h2,h3,hv,hv]
  exact eval_add c x.1 z _ _ _ _ _ _ _ _ _

end QSR.Integration.Ord.Lead.Var
