import JetTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

section
def Valid (p : Scale h O) (σ : ℕ → ℂ) (x : K) (d : FastGe.Dual) : Prop :=
  ∃ a v, p.Jet x a v ∧ Correct σ a d.val ∧ Correct σ v d.rate

variable {p : Scale h O} {σ : ℕ → ℂ} {x y : K} {a b : FastGe.Dual}

theorem terms (nz : basis σ≠0) (t u : Term55) (g : p.Jet x (eval σ t) (eval σ u)) :
    Valid p σ x (FastGe.Dual.ofTerms t u) := ⟨_,_,g,eval_spec σ nz t,eval_spec σ nz u⟩

theorem natural (p : Scale h O) (σ : ℕ → ℂ) (n : ℕ) : Valid p σ n (.lit n) := by
  exact ⟨n,0,p.lit n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Valid.neg (u : Valid p σ x a) : Valid p σ (-x) a.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Valid.add (u : Valid p σ x a) (v : Valid p σ y b) :
    Valid p σ (x+y) (a.add b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Valid.mul (u : Valid p σ x a) (v : Valid p σ y b) :
    Valid p σ (x*y) (a.mul b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Valid.pow (u : Valid p σ x a) (n : ℕ) :
    Valid p σ (x^n) (a.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Valid p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem evaluate (r : Remaining) (input : ℕ → FastGe.Dual)
    (ok : ∀ j, Valid p σ (readW0q h r (coord j)) (input j)) (q : Expr68) :
    Valid p σ (source h r q) (FastGe.Dual.expand input q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n


theorem Valid.rate (u : Valid p σ x a) (tiny : k h^2*x∈O) :
    Correct σ 0 a.rate := by
  obtain ⟨_,_,u,_,z⟩ := u
  rwa [u.zero_rate tiny] at z

end
structure Position (h : Ready u m) (O : ValuationSubring K) (w x t : ℂ) where
  p : Scale h O
  d : ℂ
  θ : ℂ
  S : ℂ
  U : ℂ
  T : ℂ
  dv : p.d=d
  ek : p.Jet (k h)⁻¹ 0 θ
  sw : p.Jet (W h) w S
  vx : p.Jet (X h) x U
  center : x=w
  vt : p.Jet (torque h/k h) t T

variable {w x t : ℂ}

theorem Position.torsion (g : Position h O w x t) (j : ℕ) :
    g.p.Jet (Tj h j) (t*x^j) (Vj t x w g.d g.U g.T j) := by
  have center := g.center
  subst x
  induction j with
  | zero => rw [pow_zero,mul_one];exact g.vt
  | succ j ih =>
    rw [Tstep]
    have m := (ih.derive g.vx).add (ih.mul g.vx)
    rw [g.dv,zero_add,mul_assoc,←pow_succ] at m
    exact m

theorem Position.normal (g : Position h O w x t) (j : ℕ) :
    g.p.Jet (δ^[j+1] (X h)) 0 ((-(g.d*w))^(j+1)*g.U) := by
  have center := g.center
  subst x
  induction j with
  | zero => rw [pow_one,←g.dv];exact g.vx.derive g.vx
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ' _ (j+1),mul_assoc]
    have m := ih.derive g.vx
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


end QSR.Integration.Ord.AxisField.Lower.FractionTj
