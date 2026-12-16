import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Transfer coprimality in a residue field to a characteristic-zero
exclusion. We only need the first polynomial to retain its degree. -/
namespace QSR.Pin
open Polynomial IsLocalization
open scoped nonZeroDivisors
noncomputable section

theorem lift_coprime {k : Type*} [Field k] (π : ℤ →+* k)
    {F G : ℤ[X]} (lc : π F.leadingCoeff ≠ 0)
    (cop : IsCoprime (F.map π) (G.map π)) :
    IsCoprime (F.primPart.map (algebraMap ℤ ℚ)) (G.primPart.map (algebraMap ℤ ℚ)) := by
  have inj := IsFractionRing.injective ℤ ℚ
  apply EuclideanDomain.isCoprime_of_dvd
  · exact fun h => (Polynomial.map_ne_zero_iff inj).mpr F.primPart_ne_zero h.1
  intro d nu hd a b
  let D := (integerNormalization ℤ⁰ d).primPart
  have hprimitive : D.IsPrimitive := isPrimitive_primPart _
  have div : D.map (algebraMap ℤ ℚ) ∣ d := by
    apply dvd_trans (Polynomial.map_dvd _ (primPart_dvd _))
    obtain ⟨⟨s,hs⟩,h⟩ := integerNormalization_map_to_map ℤ⁰ d
    rw [Subtype.coe_mk, Algebra.smul_def,algebraMap_apply] at h
    rw [h]
    have sn := mem_nonZeroDivisors_iff_ne_zero.mp hs
    have hn : algebraMap ℤ ℚ s ≠ 0 := by simpa using inj.ne sn
    have hc : IsUnit (C (algebraMap ℤ ℚ s)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
    obtain ⟨t, ht⟩ := hc.exists_right_inv
    exact ⟨t, by rw [mul_right_comm,ht,one_mul]⟩
  have aux {L : ℤ[X]} (h : d ∣ L.primPart.map (algebraMap ℤ ℚ)) : D ∣ L :=
    dvd_trans ((hprimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ L.isPrimitive_primPart).mpr
      (dvd_trans div h)) L.primPart_dvd
  have f := aux a
  have hunit := cop.isUnit_of_dvd' (Polynomial.map_dvd π f) (Polynomial.map_dvd π (aux b))
  have dn : π D.leadingCoeff ≠ 0 := by
    obtain ⟨q,hq⟩ := f
    rw [hq,leadingCoeff_mul,map_mul] at lc
    exact left_ne_zero_of_mul lc
  have deg : D.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero π dn]
    exact natDegree_eq_zero_of_isUnit hunit
  have hu : IsUnit D := by
    have h := isPrimitive_iff_isUnit_of_C_dvd.mp hprimitive (D.coeff 0)
      (dvd_of_eq (eq_C_of_natDegree_eq_zero deg).symm)
    exact (eq_C_of_natDegree_eq_zero deg).symm ▸ (isUnit_C.mpr h)
  exact nu (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd hu)

theorem exclude {k L : Type*} [Field k] [Field L] [CharZero L] (π : ℤ →+* k)
    {F G : ℤ[X]} (lc : π F.leadingCoeff ≠ 0) (gn : G ≠ 0)
    (cop : IsCoprime (F.map π) (G.map π))
    (x : L) (hf : aeval x F = 0) (hg : aeval x G = 0) : False := by
  have fn : F ≠ 0 := by
    intro he
    simp [he] at lc
  obtain ⟨u,v,h⟩ := lift_coprime π lc cop
  have eq := congrArg (aeval x) h
  rw [map_add,map_mul,map_mul,aeval_map_algebraMap,aeval_map_algebraMap,
    aeval_primPart_eq_zero fn hf, aeval_primPart_eq_zero gn hg,
    mul_zero, mul_zero,add_zero,map_one] at eq
  exact zero_ne_one eq

end
end QSR.Pin
