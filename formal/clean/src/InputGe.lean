import CodeGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

structure Position (h : Ready u m) (O : ValuationSubring K) (w x t : ℂ) where
  p : Probe h O
  d : ℂ
  θ : ℂ
  S : ℂ
  U : ℂ
  T : ℂ
  dv : p.ν=d*w
  mko : p.M/k h∈O
  ek : p.Jet (k h)⁻¹ 0 θ
  sw : p.Jet (W h) w S
  vx : p.Jet (X h) x U
  vt : p.Jet (torque h/k h) t T

variable {w x t : ℂ}

noncomputable def Tj (h : Ready u m) (j : ℕ) : K := δ^[j] (torque h)/k h

theorem Tstep (h : Ready u m) (j : ℕ) : Tj h (j+1) = δ (Tj h j) + Tj h j * X h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold Tj
  rw [Function.iterate_succ_apply',div_eq_mul_inv (δ^[j] _),Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul]
  unfold X
  field_simp
  ring

noncomputable def Vj (t x w d U T : ℂ) : ℕ → ℂ :=
  @Nat.rec (fun _ => ℂ) T (fun j v => -(d*w)*v+(v*x+(t*x^j)*U))

theorem Position.torsion (g : Position h O w x t) (j : ℕ) :
    g.p.Jet (Tj h j) (t*x^j) (Vj t x w g.d g.U g.T j) := by
  induction j with
  | zero => rw [pow_zero,mul_one];exact g.vt
  | succ j ih =>
    rw [Tstep]
    have m := ih.derive.add (ih.mul g.vx)
    rw [g.dv,zero_add,mul_assoc,←pow_succ] at m
    exact m

theorem Position.normal (g : Position h O w x t) (j : ℕ) :
    g.p.Jet (δ^[j+1] (X h)) 0 ((-(g.d*w))^(j+1)*g.U) := by
  induction j with
  | zero => rw [pow_one,←g.dv];exact g.vx.derive
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ' _ (j+1),mul_assoc]
    have m := ih.derive
    rw [g.dv] at m
    exact m

/-- Slots for the compact symbolic proof. The basis used for denominators is aw. -/
noncomputable def Position.σ (g : Position h O w x t) (r : Remaining) (j : ℕ) : ℂ :=
  if j=0 then m.a else if j=1 then t else if j=2 then w else if j=3 then m.lam else
  if j=4 then r.K₀ else if j=5 then r.m₂ 0 else if j=6 then r.m₂ 1 else
  if j=7 then r.m₂ 2 else if j=8 then r.f₃ 0 else if j=9 then r.f₃ 1 else
  if j=10 then r.f₃ 2 else if j=11 then r.f₃ 3 else if j=12 then g.U else
  if j=13 then g.T else if j=14 then g.d else if j=15 then g.θ else
  if j=16 then g.S else if j=17 then x else if j=18 then r.p₂ 0 else
  if j=19 then r.p₂ 1 else if j=20 then r.p₂ 2 else m.b

theorem Position.nz (g : Position h O w x t) (r : Remaining) (nw : w≠0) :
    basis (g.σ r)≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr m.a_ne) nw

end QSR.Integration.Ord.AxisField.Lower.FastGe
