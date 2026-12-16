import SignedW4a
import BoundW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s : K} {γ : ResidueField O}

theorem forceW4a_eval (σ : ℕ → K) : forceW4a.eval σ = force140 σ := by
  simp only [forceW4a,Form65.eval,force140]
  push_cast
  ring

theorem remainBoundW4a (c : Base139 O σ) (b : BoundW4a O σ s)
    {p q r t u v : Form65}
    (hp : Tiny134 O (σ 9) (p.eval σ)) (hq : Tiny134 O (σ 9) (q.eval σ))
    (hr : Tiny134 O (σ 9) (r.eval σ))
    (ht : t.eval σ/σ 9 ∈ O) (hu : u.eval σ/σ 9 ∈ O) (hv : v.eval σ/σ 9 ∈ O) :
    Tiny134 O s ((remainW4a p q r t u v).eval σ) := by
  have n := mul_ne_zero (pow_ne_zero 2 c.ng) c.nz
  apply shift141 n b.bs
  have h := (tinyProductW4a hp ht).add
    ((tinyProductW4a hq hu).add (tinyProductW4a hr hv))
  unfold Tiny134 at *
  rw [pow_two,mul_comm _ (σ 13)]
  change Reduces O (σ 13 * _ / _) 0
  rw [mul_div_mul_left _ _ c.nz]
  exact h

def FirstW4a (O : ValuationSubring K) (σ : ℕ → K) (γ : ResidueField O) : Prop :=
  Reduces O (coreX140.eval σ/σ 9) γ ∧ Reduces O (coreV140.eval σ/σ 9) (-γ) ∧
  Reduces O (coreB140.eval σ/σ 9) γ ∧ Reduces O (coreP140.eval σ/σ 9) 0
def SecondW4a (O : ValuationSubring K) (σ : ℕ → K) (γ : ResidueField O) : Prop :=
  Reduces O (coreX140.eval σ/σ 9) 0 ∧ Reduces O (coreV140.eval σ/σ 9) 0 ∧
  Reduces O (coreB140.eval σ/σ 9) (-(γ/2)) ∧ Reduces O (coreP140.eval σ/σ 9) (γ/2)

theorem firstSignedW4a (c : Base139 O σ) (b : BoundW4a O σ s)
    (rg : Reduces O (force140 σ) γ) (m : FirstW4a O σ γ)
    (L : Tiny134 O s (outLW4a.eval σ)) (Y : Tiny134 O s (outYW4a.eval σ)) :
    Tiny134 O s (faceL0W4a.eval σ) ∧ Tiny134 O s (faceY0W4a.eval σ) := by
  have neg {a : K} (e : Reduces O (a/σ 9) γ) : Tiny134 O (σ 9) (1*a+σ 9*(-1*force140 σ)) := by
    unfold Tiny134
    rw [one_mul,neg_one_mul,mul_neg,← sub_eq_add_neg,sub_div,mul_div_cancel_left₀ _ c.ng]
    simpa only [sub_self] using e.sub rg
  have sx : Tiny134 O (σ 9) (shiftX0W4a.eval σ) := by
    change Tiny134 O (σ 9) (((1:ℤ):K)*coreX140.eval σ+σ 9*(((-1:ℤ):K)*forceW4a.eval σ))
    rw [Int.cast_neg,Int.cast_one,forceW4a_eval]
    exact neg m.1
  have sv : Tiny134 O (σ 9) (shiftV0W4a.eval σ) := by
    change Reduces O ((((1:ℤ):K)*coreV140.eval σ+σ 9*forceW4a.eval σ)/σ 9) 0
    rw [Int.cast_one,one_mul,forceW4a_eval,add_div,mul_div_cancel_left₀ _ c.ng]
    simpa only [neg_add_cancel] using m.2.1.add rg
  have sb : Tiny134 O (σ 9) (shiftB0W4a.eval σ) := by
    change Tiny134 O (σ 9) (((1:ℤ):K)*coreB140.eval σ+σ 9*(((-1:ℤ):K)*forceW4a.eval σ))
    rw [Int.cast_neg,Int.cast_one,forceW4a_eval]
    exact neg m.2.2.1
  constructor
  · apply L.right140
    apply cmpW4a c b signedL0W4a
    unfold diffL0W4a
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply Y.right140
    apply cmpW4a c b signedY0W4a
    unfold diffY0W4a
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem secondSignedW4a (co : ConstantsIn O) (c : Base139 O σ) (b : BoundW4a O σ s)
    (rg : Reduces O (force140 σ) γ) (m : SecondW4a O σ γ)
    (L : Tiny134 O s (outLW4a.eval σ)) (Y : Tiny134 O s (outYW4a.eval σ)) :
    Tiny134 O s (faceL1W4a.eval σ) ∧ Tiny134 O s (faceY1W4a.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sx : Tiny134 O (σ 9) (shiftX1W4a.eval σ) := by
    simp only [shiftX1W4a,Form65.eval,Int.cast_one,Int.cast_zero,one_mul,mul_zero,add_zero]
    exact m.1
  have sv : Tiny134 O (σ 9) (shiftV1W4a.eval σ) := by
    simp only [shiftV1W4a,Form65.eval,Int.cast_one,Int.cast_zero,one_mul,mul_zero,add_zero]
    exact m.2.1
  have sb : Tiny134 O (σ 9) (shiftB1W4a.eval σ) := by
    change Reduces O ((((2:ℤ):K)*coreB140.eval σ+σ 9*forceW4a.eval σ)/σ 9) 0
    rw [forceW4a_eval,add_div,mul_div_assoc,mul_div_cancel_left₀ _ c.ng]
    convert ((coef136 co 2).mul m.2.2.1).add rg using 1
    push_cast
    ring
  constructor
  · apply L.right140
    apply cmpW4a c b signedL1W4a
    unfold diffL1W4a
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply Y.right140
    apply cmpW4a c b signedY1W4a
    unfold diffY1W4a
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

end QSR.Integration.Ord.AxisField.Lower
