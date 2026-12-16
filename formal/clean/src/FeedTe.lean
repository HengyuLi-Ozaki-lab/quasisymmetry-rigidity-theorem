import SecondTe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe.Up
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


open Dual
section
def Valid (p : Shift h O) (σ : ℕ → ℂ) (x : K) (d : Dual) : Prop :=
  ∃ a v, p.Jet x a v ∧ Correct σ a d.val ∧ Correct σ v d.rate

variable {p : Shift h O} {σ : ℕ → ℂ} {x y : K} {a b : Dual}

theorem terms (nz : basis σ≠0) (t u : Term55) (g : p.Jet x (eval σ t) (eval σ u)) :
    Up.Valid p σ x (ofTerms t u) := ⟨_,_,g,eval_spec σ nz t,eval_spec σ nz u⟩

theorem natural (p : Shift h O) (σ : ℕ → ℂ) (n : ℕ) : Up.Valid p σ n (.lit n) := by
  exact ⟨n,0,p.lit n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Valid.neg (u : Up.Valid p σ x a) : Up.Valid p σ (-x) a.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Valid.add (u : Up.Valid p σ x a) (v : Up.Valid p σ y b) :
    Up.Valid p σ (x+y) (a.add b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Valid.mul (u : Up.Valid p σ x a) (v : Up.Valid p σ y b) :
    Up.Valid p σ (x*y) (a.mul b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Valid.pow (u : Up.Valid p σ x a) (n : ℕ) :
    Up.Valid p σ (x^n) (a.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Up.Valid p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem evaluate (r : Remaining) (input : ℕ → Dual)
    (ok : ∀ j, Up.Valid p σ (readW0q h r (coord j)) (input j)) (q : Expr68) :
    Up.Valid p σ (source h r q) (expand input q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n


theorem Valid.zeros (u : Up.Valid p σ x a) (tiny : k h^2*x∈O) :
    Correct σ 0 a.val ∧ Correct σ 0 a.rate := by
  obtain ⟨_,_,j,v,z⟩ := u
  obtain ⟨rfl,rfl⟩ := j.vanish tiny
  exact ⟨v,z⟩

end
structure Slot (h : Ready u m) (O : ValuationSubring K) (w x t : ℂ) where
  p : Shift h O
  d : ℂ
  θ : ℂ
  S : ℂ
  U : ℂ
  T : ℂ
  dv : p.ν=d*w
  ek : p.Jet (k h)⁻¹ 0 θ
  sw : p.Jet (W h) w S
  vx : p.Jet (X h) x U
  vt : p.Jet (torque h/k h) t T

variable {w x t : ℂ}

theorem Slot.torsion (g : Slot h O w x t) (j : ℕ) :
    g.p.Jet (Tj h j) (t*x^j) (Vj t x w g.d g.U g.T j) := by
  induction j with
  | zero => rw [pow_zero,mul_one];exact g.vt
  | succ j ih =>
    rw [Tstep]
    have m := ih.derive.add (ih.mul g.vx)
    rw [g.dv,zero_add,mul_assoc,←pow_succ] at m
    exact m

theorem Slot.normal (g : Slot h O w x t) (j : ℕ) :
    g.p.Jet (δ^[j+1] (X h)) 0 ((-(g.d*w))^(j+1)*g.U) := by
  induction j with
  | zero => rw [pow_one,←g.dv];exact g.vx.derive
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ' _ (j+1),mul_assoc]
    have m := ih.derive
    rw [g.dv] at m
    exact m

/-- Slots for the compact symbolic proof. The basis used for denominators is aw. -/
noncomputable def Slot.σ (g : Slot h O w x t) (r : Remaining) (j : ℕ) : ℂ :=
  if j=0 then m.a else if j=1 then t else if j=2 then w else if j=3 then m.lam else
  if j=4 then r.K₀ else if j=5 then r.m₂ 0 else if j=6 then r.m₂ 1 else
  if j=7 then r.m₂ 2 else if j=8 then r.f₃ 0 else if j=9 then r.f₃ 1 else
  if j=10 then r.f₃ 2 else if j=11 then r.f₃ 3 else if j=12 then g.U else
  if j=13 then g.T else if j=14 then g.d else if j=15 then g.θ else
  if j=16 then g.S else if j=17 then x else if j=18 then r.p₂ 0 else
  if j=19 then r.p₂ 1 else if j=20 then r.p₂ 2 else m.b

theorem Slot.nz (g : Slot h O w x t) (r : Remaining) (nw : w≠0) :
    basis (g.σ r)≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr m.a_ne) nw


theorem adapted {σ : ℕ → ℂ} {τ : ℕ → Term55} (ok : Fixed σ τ)
    {p : Shift h O} {u : K} (n : basis σ ≠ 0) (a b : Term55)
    (z : p.Jet u (eval σ a) (eval σ b)) : Up.Valid p σ u (encoded τ a b) := by
  apply Up.terms n
  rwa [ok.subst,ok.subst]

theorem Slot.feed (g : Slot h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ) (j : ℕ) :
    Up.Valid g.p (g.σ r) (readW0q h r (coord j)) (atoms τ j) := by
  have n := g.nz r nw
  have f (v : ℕ) : Up.Valid g.p (g.σ r) (c (g.σ r v)) (constTerm τ v) := by
    apply adapted ok n (.atom v) (.lit 0)
    change g.p.Jet _ (g.σ r v) ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact g.p.constant _
  have a (u : K) (p : Term55) (m : g.p.Jet u 0 (eval (g.σ r) p)) :
      Up.Valid g.p (g.σ r) u (encoded τ (.lit 0) p) := by
    apply adapted ok n
    change g.p.Jet _ ((0:ℕ):ℂ) _
    rw [Nat.cast_zero];exact m
  have ex (d : ℕ) :
      Up.Valid g.p (g.σ r) (δ^[d+1] (X h)) (termRate τ (d+1)) :=
    a _ (.mul (.pow (.neg (.mul (.atom 14) (.atom 2))) (d+1)) (.atom 12)) (g.normal d)
  have e0 := a _ (.atom 15) g.ek
  have v (j : ℕ) : eval (g.σ r) (vterm j) = Vj t x w g.d g.U g.T j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (-(g.d*w)*eval (g.σ r) (vterm j)+
        (eval (g.σ r) (vterm j)*x+t*x^j*g.U))=_
      rw [ih]; rfl
  have ej (n0 : ℕ) : Up.Valid g.p (g.σ r) (Tj h n0) (termJet τ n0) := by
    apply adapted ok n
    rw [v]
    exact g.torsion n0
  by_cases hj : j≤22
  · interval_cases j
    · exact e0
    · exact f 0
    · exact f 21
    · exact f 3
    · exact f 4
    · exact f 18
    · exact f 19
    · exact f 20
    · exact f 5
    · exact f 6
    · exact f 7
    · exact f 8
    · exact f 9
    · exact f 10
    · exact f 11
    · exact adapted ok n (.atom 2) (.atom 16) g.sw
    · exact adapted ok n (.atom 17) (.atom 12) g.vx
    · exact ex 0
    · exact ex 1
    · exact ex 2
    · exact ej 0
    · exact ej 1
    · exact ej 2
  unfold coord atoms
  split_ifs <;> first | omega | exact ej 3

theorem Slot.zeros (g : Slot h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ)
    (row : Expr68) (tiny : k h^2*source h r row∈O) :
    Correct (g.σ r) 0 (Dual.expand (atoms τ) row).val ∧
    Correct (g.σ r) 0 (Dual.expand (atoms τ) row).rate :=
  (Up.evaluate r (atoms τ) (g.feed r nw ok) row).zeros tiny

end QSR.Integration.Ord.AxisField.Lower.FastGe.Up

