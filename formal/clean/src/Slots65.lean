import Forms65
import Taylor65

/-! First variations of all of the field slots on the same finite chart.
The parameter is s/8 so the slopes involve no reciprocals of Q. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

theorem flatSlots65 {F : Type} [Field F] {O : ValuationSubring F}
    {x b ε t : F} (hb : b ∈ O) (he : ε ≠ 0) (ht : t ≠ 0)
    (ratio : ε/t ∈ O) (flat : Reduces O ((x-b)/ε) 0) :
    Taylor65 O t x b 0 := by
  have r := flat.mul (Reduces.self (⟨_,ratio⟩ : O))
  change Reduces O ((x-b)/ε * (ε/t)) _ at r
  rw [zero_mul,div_mul_div_cancel₀ he] at r
  refine ⟨hb,_,as_member r,?_,by rw [sub_zero]; exact r⟩
  field_simp

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

include p in
theorem coordSlots65 (Q : ℂ) (s : K) (y : Fin 13 → ResidueField O)
    (hQ : Q^2 = 8) (rQ : Reduces O (algebraMap ℂ K Q) (residue O c.V))
    (dir : Direction64 O (deviation64 h c Q) s y) (i : Fin 13) :
    Taylor65 O (s/8) (coords64 h c i) (point64 (algebraMap ℂ K Q) i)
      ((if i.val % 2 = 1 ∨ i = 12 then algebraMap ℂ K Q else 8) * (deviation64 h c Q i / s)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h8 : (algebraMap ℂ K Q)^2 = 8 := by rw [← map_pow,hQ,map_ofNat]
  have hmem : (8:K) ∈ O := by simpa only [h8] using O.pow_mem (as_member rQ) 2
  have ha : (if i.val % 2 = 1 ∨ i = 12 then algebraMap ℂ K Q else 8) ∈ O := by
    split
    · exact as_member rQ
    · exact hmem
  have h0 := as_member (p.base.specialize (point64 Q i))
  rw [map_point64] at h0
  refine ⟨h0,_,O.toSubring.mul_mem ha (as_member (dir.2.2.1 i)),?_,?_⟩
  · unfold deviation64
    rw [map_point64]
    have nz := dir.1
    split
    · generalize point64 (algebraMap ℂ K Q) i = b
      generalize coords64 h c i = x
      field_simp
      linear_combination (s * (b - x)) * h8
    · rw [map_one]
      field_simp
      ring
  · rw [sub_self]
    exact Reduces.zero O

include p in
theorem slots65 (cen : GeneralCenter h O) (e : residue O c.e = 1)
    (Q : ℂ) (s : K) (y : Fin 13 → ResidueField O) (hQ : Q^2 = 8)
    (rQ : Reduces O (algebraMap ℂ K Q) (residue O c.V))
    (dir : Direction64 O (deviation64 h c Q) s y) :
    let ρ := lift65 (symbol55 h r) (algebraMap ℂ K Q) (fun i => deviation64 h c Q i / s)
    (∀ i : ℕ, i < 36 → Taylor65 O (s/8) (((δ (k h))⁻¹)^order63 6 i * symbol55 h r i)
      (Form65.eval ρ (pointForm65 i)) (Form65.eval ρ (speedForm65 i))) ∧
      Taylor65 O (s/8) ((δ (k h))⁻¹) 0 (Form65.eval ρ epsForm65) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pick := coordSlots65 h p c Q s y hQ rQ dir
  have ee : c.e = 1 := c.chart.resolve_right (fun a => one_ne_zero (e.symm.trans a.1))
  let ε := ((δ (k h))⁻¹)
  let q := algebraMap ℂ K Q
  let Y := fun i => deviation64 h c Q i / s
  have he : ε ≠ 0 := inv_ne_zero cen.nonzero
  have nt : s/8 ≠ 0 := div_ne_zero dir.1 (by norm_num)
  have endv : Taylor65 O (s/8) ε 0 (q*Y 12) := pick 12
  have ratio : ε/(s/8) ∈ O := by
    obtain ⟨u,hu,eq,_⟩ := endv.term
    rw [eq,zero_add,mul_div_cancel_left₀ _ nt]
    exact hu
  have c0 : Taylor65 O (s/8) (k h) 1 0 := by
    exact flatSlots65 O.one_mem he nt ratio (by simpa only [pow_one] using cen.curv_order 1)
  have c1 : Taylor65 O (s/8) (j h) 0 0 := by
    exact flatSlots65 O.zero_mem he nt ratio (by simpa only [pow_one,sub_zero] using cen.shear_order 1)
  have c23 : Taylor65 O (s/8) (δ (j h)) 0 0 := by
    exact flatSlots65 O.zero_mem he nt ratio (by simpa only [pow_one,sub_zero] using cen.rate_order 1)
  have c17 : Taylor65 O (s/8) (ε^1 * δ (k h)) 1 0 := by
    unfold ε
    rw [pow_one,inv_mul_cancel₀ cen.nonzero]
    exact Taylor65.constant _ O.one_mem
  have const (x : ℝ) : Taylor65 O (s/8) (ε^0 * realInclusion x) (realInclusion x) ((0:ℤ):K) := by
    rw [pow_zero,one_mul,Int.cast_zero]
    exact Taylor65.constant _ (as_member (p.base.specialize (x:ℂ)))
  have jet (n : ℕ) (x : K) : seed58 h c n x = ε^n * δ^[n] x := by
    unfold seed58
    rw [ee,show ((1:O):K) = (1:K) from rfl,one_pow,mul_one]
  refine ⟨?_, endv⟩
  intro i hi
  interval_cases i
  · change Taylor65 O (s/8) (ε^0 * (k h)) ((1:ℤ):K) ((0:ℤ):K)
    simpa only [Int.cast_zero,Int.cast_one,pow_zero,one_mul] using c0
  · change Taylor65 O (s/8) (ε^0 * (j h)) ((0:ℤ):K) ((0:ℤ):K)
    simpa only [Int.cast_zero,Int.cast_one,pow_zero,one_mul] using c1
  · exact const m.a
  · exact const m.b
  · exact const m.lam
  · exact const r.K₀
  · exact const (r.p₂ 0)
  · exact const (r.p₂ 1)
  · exact const (r.p₂ 2)
  · exact const (r.m₂ 0)
  · exact const (r.m₂ 1)
  · exact const (r.m₂ 2)
  · exact const (r.f₃ 0)
  · exact const (r.f₃ 1)
  · exact const (r.f₃ 2)
  · exact const (r.f₃ 3)
  · exact const r.n₂
  · change Taylor65 O (s/8) (ε^1 * (δ (k h))) ((1:ℤ):K) ((0:ℤ):K)
    simpa only [Int.cast_zero,Int.cast_one,pow_zero,one_mul] using c17
  · change Taylor65 O (s/8) (ε^2 * δ^[2] (k h)) ((1:ℤ):K) (((8:ℤ):K)*Y 0)
    have w : Taylor65 O (s/8) (seed58 h c 2 (k h)) (1) (8*Y 0) := pick 0
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^3 * δ^[3] (k h)) ((-1:ℤ):K) (((8:ℤ):K)*Y 2)
    have w : Taylor65 O (s/8) (seed58 h c 3 (k h)) (-1) (8*Y 2) := pick 2
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^4 * δ^[4] (k h)) ((5:ℤ):K) (((8:ℤ):K)*Y 4)
    have w : Taylor65 O (s/8) (seed58 h c 4 (k h)) (5) (8*Y 4) := pick 4
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^5 * δ^[5] (k h)) ((-11:ℤ):K) (((8:ℤ):K)*Y 6)
    have w : Taylor65 O (s/8) (seed58 h c 5 (k h)) (-11) (8*Y 6) := pick 6
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^6 * δ^[6] (k h)) ((-11:ℤ):K) (((8:ℤ):K)*Y 8)
    have w : Taylor65 O (s/8) (seed58 h c 6 (k h)) (-11) (8*Y 8) := pick 8
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^0 * (δ (j h))) ((0:ℤ):K) ((0:ℤ):K)
    simpa only [Int.cast_zero,Int.cast_one,pow_zero,one_mul] using c23
  · change Taylor65 O (s/8) (ε^2 * δ^[2] (j h)) (((1:ℤ):K)*q) (q*Y 1)
    have w : Taylor65 O (s/8) (seed58 h c 2 (j h)) q (q*Y 1) := pick 1
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^3 * δ^[3] (j h)) (((-6:ℤ):K)*q) (q*Y 3)
    have w : Taylor65 O (s/8) (seed58 h c 3 (j h)) (-6*q) (q*Y 3) := pick 3
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^4 * δ^[4] (j h)) (((26:ℤ):K)*q) (q*Y 5)
    have w : Taylor65 O (s/8) (seed58 h c 4 (j h)) (26*q) (q*Y 5) := pick 5
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^5 * δ^[5] (j h)) (((-60:ℤ):K)*q) (q*Y 7)
    have w : Taylor65 O (s/8) (seed58 h c 5 (j h)) (-60*q) (q*Y 7) := pick 7
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^6 * δ^[6] (j h)) (((-476:ℤ):K)*q) (q*Y 9)
    have w : Taylor65 O (s/8) (seed58 h c 6 (j h)) (-476*q) (q*Y 9) := pick 9
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · exact const r.C₂
  · exact const (r.m₃ 0)
  · exact const (r.m₃ 1)
  · exact const (r.m₃ 2)
  · exact const (r.m₃ 3)
  · change Taylor65 O (s/8) (ε^7 * δ^[7] (k h)) ((491:ℤ):K) (((8:ℤ):K)*Y 10)
    have w : Taylor65 O (s/8) (seed58 h c 7 (k h)) (491) (8*Y 10) := pick 10
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
  · change Taylor65 O (s/8) (ε^7 * δ^[7] (j h)) (((9576:ℤ):K)*q) (q*Y 11)
    have w : Taylor65 O (s/8) (seed58 h c 7 (j h)) (9576*q) (q*Y 11) := pick 11
    rw [jet] at w
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul] using w
end QSR.Integration.Ord.AxisField.Fast
