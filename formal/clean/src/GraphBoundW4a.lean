import JetsW4a
import SolvedW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K} {aa : ResidueField O}

structure SpanW4a (O : ValuationSubring K) (σ : ℕ → K) (t : K) : Prop where
  mt : σ 9 / t ∈ O
  mz : σ 13 / t ∈ O

theorem moveRatioW4a (ns : s ≠ 0) (h : x/s ∈ O) (d : s/t ∈ O) : x/t ∈ O := by
  have e := O.mul_mem _ _ h d
  rwa [div_mul_div_cancel₀ ns] at e

theorem goW4a (c : Base139 O σ) (j : SpanW4a O σ t)
    (b : BoundW4a O σ (monW4a.eval σ)) :
    BoundW4a O σ (σ 13 * (σ 9*t)) := by
  have mt : monW4a.eval σ/(σ 13 * (σ 9*t)) ∈ O := by
    rw [monW4a_eval,pow_two,mul_comm _ (σ 13),mul_div_mul_left _ _ c.nz,
      mul_div_mul_left _ _ c.ng]
    exact j.mt
  have ns : monW4a.eval σ ≠ 0 := by
    rw [monW4a_eval]
    exact mul_ne_zero (pow_ne_zero 2 c.ng) c.nz
  exact ⟨b.toBound140,b.cor,moveRatioW4a ns b.bm mt,moveRatioW4a ns b.bn mt,
    by rw [← monW4a_eval]; exact mt⟩

theorem gBoundW4a (c : Base139 O σ) (j : SpanW4a O σ t)
    (b : Bound140 O σ (σ 9)) : (σ 1 + ((1:ℤ):K)) / t ∈ O := by
  have mb := moveRatioW4a c.ng b.hb j.mt
  have e := O.sub_mem mb (O.mul_mem _ _ j.mz (O.pow_mem (c.mem 1) 2))
  convert e using 1
  simp only [coreB140,Form65.eval]
  push_cast
  ring

theorem pertSpanW4a (c : Base139 O σ) (j : SpanW4a O σ t)
    (b : Bound140 O σ (σ 9)) (p q r u a g : Form65) :
    (jPertW4a p q r u a g).eval σ/t ∈ O := by
  have term {x : K} (m : x/t ∈ O) (y : Form65) : x*y.eval σ/t ∈ O := by
    rw [← div_mul_eq_mul_div]
    exact O.mul_mem _ _ m (member131 c.mem y)
  change ((pert140 p (.lit 0) q r u).eval σ +
    (σ 13*a.eval σ + (σ 1+((1:ℤ):K))*g.eval σ))/t ∈ O
  rw [add_div,add_div]
  exact O.add_mem _ _ (moveRatioW4a c.ng (pert_bound140 c b _ _ _ _ _) j.mt)
    (O.add_mem _ _ (term j.mz a) (term (gBoundW4a c j b) g))

theorem gapSpanW4a (co : ConstantsIn O) (c : Base139 O σ) (j : SpanW4a O σ t)
    (b : Bound140 O σ (σ 9))
    {p q r u v w a g : Form65}
    (hp : Tiny134 O (σ 9) (p.eval σ)) (hq : Tiny134 O (σ 9) (q.eval σ))
    (hr : Tiny134 O (σ 9) (r.eval σ))
    (hu : u.eval σ/t ∈ O) (hv : v.eval σ/t ∈ O) (hw : w.eval σ/t ∈ O) :
    Tiny134 O (σ 13 * (σ 9*t)) ((jGapW4a p q r u v w a g).eval σ) := by
  have term {x : K} (m : x/t ∈ O) (y : Form65) : x*y.eval σ/t ∈ O := by
    rw [← div_mul_eq_mul_div]
    exact O.mul_mem _ _ m (member131 c.mem y)
  have h : Reduces O (σ 1+((1:ℤ):K)) 0 := by
    convert c.gv.add (coef136 co 1) using 1
    norm_num
  have tiny : Tiny134 O (σ 9) (σ 9*(σ 1+((1:ℤ):K))) := by
    unfold Tiny134
    rw [mul_div_cancel_left₀ _ c.ng]
    exact h
  have me := O.add_mem _ _ (term (gBoundW4a c j b) a) (term j.mz g)
  rw [← add_div] at me
  have first := (tinyProductW4a hp hu).add
    ((tinyProductW4a hq hv).add (tinyProductW4a hr hw))
  have e := first.add (tinyProductW4a tiny me)
  unfold Tiny134
  change Reduces O (σ 13 * _ / _) 0
  rw [mul_div_mul_left _ _ c.nz]
  exact e

theorem mixSpanW4a (c : Base139 O σ) (j : SpanW4a O σ t)
    (o : ObservedW4a O σ (monW4a.eval σ))
    (m n r : ℤ) {p : Form65} (ep : Tiny134 O (σ 9 * σ 13) (p.eval σ)) :
    Tiny134 O (σ 13 * (σ 9*t)) ((jMixW4a m n r p).eval σ) := by
  obtain ⟨q,y,l,w⟩ := o
  have eq : Tiny134 O (monW4a.eval σ) (jQW4a.eval σ) := by
    unfold jQW4a
    exact combine_small140 c _ _ _ q l w
  have er : Tiny134 O (monW4a.eval σ) (jRW4a.eval σ) := by
    unfold jRW4a
    exact combine_small140 c _ _ _ y l w
  have ns : monW4a.eval σ ≠ 0 := by
    rw [monW4a_eval]
    exact mul_ne_zero (pow_ne_zero 2 c.ng) c.nz
  have mt : monW4a.eval σ/(σ 13 * (σ 9*t)) ∈ O := by
    rw [monW4a_eval,pow_two,mul_comm _ (σ 13),mul_div_mul_left _ _ c.nz,
      mul_div_mul_left _ _ c.ng]
    exact j.mt
  have z : Tiny134 O (σ 13 * (σ 9*t)) ((Form65.mul jScaleW4a p).eval σ) := by
    have e0 := tinyProductW4a ep j.mz
    have e1 := (e0.mul (c.mem 2)).num 6912
    change Tiny134 O _ (((((6912:ℤ):K)*σ 2)*σ 13)*p.eval σ)
    convert e1 using 1 <;> ring
  exact combine_small140 c (.lit m) (.lit n) (.lit r)
    (shift141 ns mt eq) (shift141 ns mt er) z

theorem extractW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    {r : Form65}
    (e : Tiny134 O (σ 13 * (σ 9*t)) ((Form65.mul jScaleW4a r).eval σ)) :
    Tiny134 O (σ 9*t) (r.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  change Tiny134 O _ (((((6912:ℤ):K)*σ 2)*σ 13)*r.eval σ) at e
  unfold Tiny134 at e
  rw [mul_assoc (((6912:ℤ):K)*σ 2),mul_left_comm,mul_div_mul_left _ _ c.nz] at e
  exact Tiny134.cancel e ((coef136 co 6912).mul ra) (mul_ne_zero (by norm_num) na)

end QSR.Integration.Ord.AxisField.Lower
