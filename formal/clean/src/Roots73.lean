import Rates73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

open Polynomial in
theorem lift73 {F : Type} [Field F] [Algebra ℂ F] {z : F}
    (p : Q73 z 1 = 0) : ∃ c : ℂ, algebraMap ℂ F c = z := by
  have alg : IsAlgebraic ℂ z := by
    let P : Polynomial ℂ := 1680*Polynomial.X^5-7920*Polynomial.X^4+21110*Polynomial.X^3-31330*Polynomial.X^2+27311*Polynomial.X-10434
    refine ⟨P,?_,?_⟩
    · intro e
      have q := congrArg (Polynomial.eval 0) e
      norm_num [P] at q
    · simpa only [Q73,one_pow,mul_one,P,map_add,map_mul,map_pow,map_ofNat,map_sub,aeval_X] using p
  have hi := alg.isIntegral
  have hq : (minpoly ℂ z).leadingCoeff = 1 := minpoly.monic hi
  have h : (minpoly ℂ z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have a : aeval z (minpoly ℂ z) = 0 := minpoly.aeval ℂ z
  rw [eq_X_add_C_of_degree_eq_one h, hq, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at a
  exact ⟨-(minpoly ℂ z).coeff 0,by rw [map_neg];exact a.symm⟩


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

theorem conflict73 {F : Type} [Field F] [CharZero F] {z : F}
    (p : Q73 z 1 = 0) (q : z^2-2*z+4=0) : False := by
  unfold Q73 at p
  have v : 1131*z-234=0 := by
    linear_combination p-(1680*z^3-4560*z^2+5270*z-2550)*q
  have zz : z=234/1131 := by linear_combination v/1131
  rw [zz] at q
  norm_num at q

include co g hx hy hd he in
theorem noQ73 (nz : x ≠ 0 ∨ y ≠ 0) : Q73 x y ≠ 0 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  intro s
  have ny : y ≠ 0 := by
    intro q
    have nx := nz.resolve_right (not_not.mpr q)
    rw [q] at s
    simp [Q73,nx] at s
  let z := x/y
  have eq : x=z*y := (div_mul_cancel₀ _ ny).symm
  have p : Q73 z 1 = 0 := by
    rw [eq] at s
    apply mul_right_injective₀ (pow_ne_zero 5 ny)
    unfold Q73 at s ⊢
    linear_combination s
  obtain ⟨c,hc⟩ := lift73 p
  change putConstant co c = z at hc
  have rc := co.specialize c
  rw [hc] at rc
  have r := hx.sub (rc.mul hy)
  rw [mul_left_comm (algebraMap ℂ K c),← mul_sub,← eq,sub_self] at r
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mu := l (first_coords h).2.2.1
  have my : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
  have b := Rate73.small g (sub_mem mx (mul_mem ((intrinsic h).algebraMap_mem c) my)) r
  rw [← pow_two,map_sub,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,
    add_zero,smul_eq_mul,mul_sub,mul_left_comm (η^2) (algebraMap ℂ K c)] at b
  have hq := (hd.sub (rc.mul he)).unique b
  rw [eq] at hq
  apply conflict73 p
  apply mul_right_injective₀ (show 2*y^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ny))
  linear_combination hq

end QSR.Integration.Ord.AxisField.Lower
