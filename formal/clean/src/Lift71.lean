import Scale69
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

open Polynomial in
theorem lift71 {F : Type} [Field F] [Algebra ℂ F] {z : F}
    (p : 4*z^4-z^3+22*z-8=0) : ∃ c : ℂ, algebraMap ℂ F c = z := by
  have alg : IsAlgebraic ℂ z := by
    let P : Polynomial ℂ := 4*Polynomial.X^4-Polynomial.X^3+22*Polynomial.X-8
    refine ⟨P,?_,?_⟩
    · intro e
      have q := congrArg (Polynomial.eval 0) e
      norm_num [P] at q
    · simpa only [P,map_add,map_mul,map_pow,map_ofNat,map_sub,aeval_X] using p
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

theorem const71 (co : ConstantsIn O) (g : Tangent69 h O η) {p : K}
    (mem : p ∈ intrinsic h) {z : ResidueField O} (red : Reduces O p z)
    (pol : 4*z^4-z^3+22*z-8=0) : Reduces O (η*δ p) 0 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨c,hc⟩ := lift71 pol
  change putConstant co c = z at hc
  have sm := red.sub (co.specialize c)
  rw [hc,sub_self] at sm
  have d := g.ideal _ (sub_mem mem ((intrinsic h).algebraMap_mem c)) sm
  rwa [map_sub,Derivation.map_algebraMap,sub_zero] at d

theorem derive71 {x : K} (nx : x ≠ 0) :
    η*δ (δ x / x^2) =
      ((η*x)*(η^3*δ (δ x))-2*(η^2*δ x)^2)/(η*x)^3 := by
  by_cases ne : η=0
  · simp [ne]
  rw [div_eq_mul_inv,pow_two,Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower
