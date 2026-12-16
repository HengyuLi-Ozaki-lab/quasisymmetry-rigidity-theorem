import InputGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

noncomputable def substitute (τ : ℕ → Term55) : Term55 → Term55 :=
  @Term55.rec (fun _ => Term55) τ .lit
    (fun _ _ a b => .add a b) (fun _ _ a b => .mul a b) (fun _ a => .neg a)
    (fun _ a => .inv a) (fun _ a => .der a) (fun _ _ a b => .sub a b)
    (fun _ _ a b => .div a b) (fun _ n a => .pow a n)

def Fixed (σ : ℕ → ℂ) (τ : ℕ → Term55) : Prop := ∀ j, eval σ (τ j)=σ j

theorem Fixed.subst {σ : ℕ → ℂ} {τ : ℕ → Term55} (ok : Fixed σ τ)
    (q : Term55) : eval σ (substitute τ q)=eval σ q := by
  induction q with
  | atom i => exact ok i
  | lit _ | der => rfl
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | sub _ _ a b => exact congrArg₂ (·-·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | div _ _ a b => exact congrArg₂ (·/·) a b
  | neg _ h => exact congrArg Neg.neg h
  | inv _ h => exact congrArg Inv.inv h
  | pow _ n h => exact congrArg (fun z => z^n) h

noncomputable def encoded (τ : ℕ → Term55) (a b : Term55) : Dual :=
  .ofTerms (substitute τ a) (substitute τ b)

theorem Fixed.jet {σ : ℕ → ℂ} {τ : ℕ → Term55} (ok : Fixed σ τ)
    {p : Probe h O} {u : K} (n : basis σ ≠ 0) (a b : Term55)
    (z : p.Jet u (eval σ a) (eval σ b)) : Dual.Valid p σ u (encoded τ a b) := by
  apply Dual.terms n
  rwa [ok.subst,ok.subst]

noncomputable def vterm : ℕ → Term55 :=
  @Nat.rec (fun _ => Term55) (.atom 13)
    (fun j v => .add (.mul (.neg (.mul (.atom 14) (.atom 2))) v)
      (.add (.mul v (.atom 17)) (.mul (.mul (.atom 1) (.pow (.atom 17) j)) (.atom 12))))

noncomputable def termJet (τ : ℕ → Term55) (j : ℕ) : Dual :=
  encoded τ (.mul (.atom 1) (.pow (.atom 17) j)) (vterm j)

noncomputable def termRate (τ : ℕ → Term55) (j : ℕ) : Dual :=
  encoded τ (.lit 0) (.mul (.pow (.neg (.mul (.atom 14) (.atom 2))) j) (.atom 12))

noncomputable def constTerm (τ : ℕ → Term55) (j : ℕ) : Dual := encoded τ (.atom j) (.lit 0)

noncomputable def atoms (τ : ℕ → Term55) (j : ℕ) : Dual :=
  if j=0 then encoded τ (.lit 0) (.atom 15) else
  if j=1 then constTerm τ 0 else if j=2 then constTerm τ 21 else
  if j=3 then constTerm τ 3 else if j=4 then constTerm τ 4 else
  if j≤7 then constTerm τ (j+13) else if j≤14 then constTerm τ (j-3) else
  if j=15 then encoded τ (.atom 2) (.atom 16) else
  if j=16 then encoded τ (.atom 17) (.atom 12) else
  if j≤19 then termRate τ (j-16) else if j≤22 then termJet τ (j-20) else termJet τ 3

theorem Position.feed (g : Position h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ) (j : ℕ) :
    Dual.Valid g.p (g.σ r) (readW0q h r (coord j)) (atoms τ j) := by
  have n := g.nz r nw
  have f (v : ℕ) : Dual.Valid g.p (g.σ r) (c (g.σ r v)) (constTerm τ v) := by
    apply ok.jet n (.atom v) (.lit 0)
    change g.p.Jet _ (g.σ r v) ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact g.p.constant _
  have a (u : K) (p : Term55) (m : g.p.Jet u 0 (eval (g.σ r) p)) :
      Dual.Valid g.p (g.σ r) u (encoded τ (.lit 0) p) := by
    apply ok.jet n
    change g.p.Jet _ ((0:ℕ):ℂ) _
    rw [Nat.cast_zero];exact m
  have ex (d : ℕ) :
      Dual.Valid g.p (g.σ r) (δ^[d+1] (X h)) (termRate τ (d+1)) :=
    a _ (.mul (.pow (.neg (.mul (.atom 14) (.atom 2))) (d+1)) (.atom 12)) (g.normal d)
  have e0 := a _ (.atom 15) g.ek
  have v (j : ℕ) : eval (g.σ r) (vterm j) = Vj t x w g.d g.U g.T j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (-(g.d*w)*eval (g.σ r) (vterm j)+
        (eval (g.σ r) (vterm j)*x+t*x^j*g.U))=_
      rw [ih]; rfl
  have ej (n0 : ℕ) : Dual.Valid g.p (g.σ r) (Tj h n0) (termJet τ n0) := by
    apply ok.jet n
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
    · exact ok.jet n (.atom 2) (.atom 16) g.sw
    · exact ok.jet n (.atom 17) (.atom 12) g.vx
    · exact ex 0
    · exact ex 1
    · exact ex 2
    · exact ej 0
    · exact ej 1
    · exact ej 2
  unfold coord atoms
  split_ifs <;> first | omega | exact ej 3

theorem Position.zeros (g : Position h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ)
    (row : Expr68) (tiny : Reduces O (k h*source h r row) 0) :
    Correct (g.σ r) 0 (Dual.expand (atoms τ) row).val ∧
    Correct (g.σ r) 0 (Dual.expand (atoms τ) row).rate :=
  (Dual.evaluate r (atoms τ) (g.feed r nw ok) row).zeros tiny g.ek.member g.mko

end QSR.Integration.Ord.AxisField.Lower.FastGe
