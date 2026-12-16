import Errors140
import TestQRT140
import TestEnd140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

theorem Tiny134.right140 (p : Tiny134 O s x) (q : Tiny134 O s (x-y)) :
    Tiny134 O s y := by
  have e := p.sub q
  rwa [sub_sub_cancel] at e

theorem Tiny134.zero140 (O : ValuationSubring K) (s : K) : Tiny134 O s 0 := by
  unfold Tiny134
  rw [zero_div]
  simpa using Reduces.self (0 : O)

theorem combine_small140 (c : Base139 O σ) (p q r : Form65) {f g k : Form65}
    (e : Tiny134 O s (f.eval σ)) (d : Tiny134 O s (g.eval σ))
    (a : Tiny134 O s (k.eval σ)) :
    Tiny134 O s ((combine140 p q r f g k).eval σ) :=
  (e.mul (member131 c.mem p)).add ((d.mul (member131 c.mem q)).add
      (a.mul (member131 c.mem r)))

theorem extra_small140 (co : ConstantsIn O) (c : Base139 O σ) (b : Bound140 O σ s) :
    Tiny134 O (s^2) (extra140.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have g0 := c.gv.add (coef136 co 1)
  norm_num at g0
  have aux (p q : Form65) :
      Tiny134 O (s^2) ((σ 1+((1:ℤ):K))*(p.eval σ*varM139.eval σ+q.eval σ*varN139.eval σ)) := by
    have m := O.mul_mem _ _ (member131 c.mem p) b.hm
    have n := O.mul_mem _ _ (member131 c.mem q) b.hn
    unfold Tiny134
    rw [mul_div_assoc,add_div,mul_div_assoc,mul_div_assoc,Int.cast_one]
    simpa only [zero_mul] using g0.mul (Reduces.self (⟨_,O.add_mem _ _ m n⟩ : O))
  unfold extra140
  exact aux (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-48))) (.lit (68)))) (.lit (-7))) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-32))) (.lit (52)))) (.lit (-6)))

variable (co : ConstantsIn O) (c : Base139 O σ) (b : Bound140 O σ s)
    (eC : Tiny134 O (s^2) (linC140.eval σ))
    (eH : Tiny134 O (s^2) (linH140.eval σ))
    (eD : Tiny134 O (s^2) (linD140.eval σ))

include co c b eC eH eD in
theorem takeQ140 {aa : ResidueField O} (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (e : Tiny134 O (s^2) (linG140.eval σ)) :
    Tiny134 O (s^2) (obsQ140.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rel := cmp_small140 c b testQ140 (show Tiny134 O (s^2) ((Form65.lit 0).eval σ) by
    change Tiny134 O _ ((0:ℤ):K)
    rw [Int.cast_zero]
    exact Tiny134.zero140 O _)
  have mix : Tiny134 O (s^2) (mixQ140.eval σ) := by
    unfold mixQ140
    exact combine_small140 c _ _ _ eC eH eD
  have out := ((e.num 1).add mix).right140 rel
  exact out.cancel (ra.mul (coef136 co 12)) (mul_ne_zero na (by norm_num))

include co c b eC eH eD in
theorem takeR140
    (e : Tiny134 O (s^2) (linJ140.eval σ)) :
    Tiny134 O (s^2) (obsR140.eval σ) := by
  have rel := cmp_small140 c b testR140 (show Tiny134 O (s^2) ((Form65.lit 0).eval σ) by
    change Tiny134 O _ ((0:ℤ):K)
    rw [Int.cast_zero]
    exact Tiny134.zero140 O _)
  have mix : Tiny134 O (s^2) (mixR140.eval σ) := by
    unfold mixR140
    exact combine_small140 c _ _ _ eC eH eD
  have out := ((e.num 6).add mix).right140 rel
  exact Tiny134.unit138 co 6 (by decide) out

include co c b eC eH eD in
theorem takeT140
    (e : Tiny134 O (s^2) (linK140.eval σ)) :
    Tiny134 O (s^2) (obsT140.eval σ) := by
  have rel := cmp_small140 c b testT140 (show Tiny134 O (s^2) ((Form65.lit 0).eval σ) by
    change Tiny134 O _ ((0:ℤ):K)
    rw [Int.cast_zero]
    exact Tiny134.zero140 O _)
  have mix : Tiny134 O (s^2) (mixT140.eval σ) := by
    unfold mixT140
    exact combine_small140 c _ _ _ eC eH eD
  have out := ((e.num 6).add mix).right140 rel
  exact Tiny134.unit138 co 6 (by decide) out

include co c b in
theorem obs_end140 (eQ : Tiny134 O (s^2) (obsQ140.eval σ))
    (eR : Tiny134 O (s^2) (obsR140.eval σ)) (eT : Tiny134 O (s^2) (obsT140.eval σ)) :
    Tiny134 O (s^2) (lead140.eval σ) := by
  have rel := cmp_small140 c b testEnd140 (extra_small140 co c b)
  have left : Tiny134 O (s^2) (endMix140.eval σ) := by
    unfold endMix140
    exact combine_small140 c _ _ _ eQ eR eT
  exact left.right140 rel

end QSR.Integration.Ord.AxisField.Lower
