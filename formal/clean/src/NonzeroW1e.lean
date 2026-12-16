import CircleW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B₀ Ψ}
    {h : Ready u₀ mark} {O : ValuationSubring K} {η : K}

theorem noLineW1e {A D L V : K} (na : A ≠ 0) (nl : δ L ≠ 0)
    (da : δ A = 0) (dd : δ D = 0) (eq : V^2=L^2-2) :
    A*L+D*V ≠ 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro law
  have e := congrArg δ eq
  have z := congrArg δ law
  simp only [Derivation.leibniz_pow,map_sub,derivative_numeral δ 2,nsmul_eq_mul,
    smul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,sub_zero] at e
  simp only [map_add,Derivation.leibniz,smul_eq_mul,da,dd,mul_zero,add_zero,map_zero] at z
  apply mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) na) nl
  linear_combination A*δ L*eq - V^2*z + L*δ L*law + D*V/2*e

theorem nonzeroW1e (h : Ready u₀ mark) {α β : ℝ}
    (dk : δ (k h) ≠ 0) (ha : α ≠ 0)
    (law : (j h-realInclusion β)^2+((k h)⁻¹^2-(realInclusion α)⁻¹)^2=2*((realInclusion α)⁻¹)^2) :
    let H := (realInclusion α)⁻¹
    let B := realInclusion β
    let a := realInclusion mark.a
    let b := realInclusion mark.b
    let V := k h^2*(j h-B)
    (b+a*(B^2+H^2))*(H*k h^2+1)+2*a*B*H*V ≠ 0 := by
  intro H B a b V
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A := b+a*(B^2+H^2)
  let D := 2*a*B*H
  let L := H*k h^2+1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nh : H ≠ 0 := inv_ne_zero ((map_ne_zero realInclusion).mpr ha)
  have realA : realInclusion (mark.b+mark.a*(β^2+α⁻¹^2)) = A := by
    dsimp only [A,a,b,B,H]
    rw [map_add,map_mul,map_add,map_pow,map_pow,map_inv₀]
  have realD : realInclusion (2*mark.a*β*α⁻¹) = D := by
    dsimp only [D,a,B,H]
    rw [map_mul,map_mul,map_mul,map_inv₀,map_ofNat]
  have na : A ≠ 0 := by
    rw [← realA]
    apply (map_ne_zero realInclusion).mpr
    suffices pos : 0 < mark.a*(mark.b+mark.a*(β^2+α⁻¹^2)) from
      right_ne_zero_of_mul pos.ne'
    rw [mul_add,←mul_assoc,←sq]
    exact add_pos_of_pos_of_nonneg mark.laws.elliptic (mul_nonneg (sq_nonneg _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have fixed (x : ℝ) : δ (realInclusion x) = 0 := Derivation.map_algebraMap _ (x:ℂ)
  have da : δ A = 0 := by rw [← realA,fixed]
  have dd : δ D = 0 := by rw [← realD,fixed]
  have dh : δ H = 0 := by dsimp only [H];rw [←map_inv₀,fixed]
  have nl : δ L ≠ 0 := by
    dsimp only [L]
    rw [map_add,Derivation.map_one_eq_zero,add_zero,Derivation.leibniz,dh,
      smul_zero,add_zero,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
    exact mul_ne_zero nh (mul_ne_zero two_ne_zero (mul_ne_zero nk dk))
  have eq : V^2=L^2-2 := by
    change (j h-B)^2+((k h)⁻¹^2-H)^2=2*H^2 at law
    have e := congrArg (fun z : K => (k h^2)^2*z) law
    dsimp only at e
    rw [mul_add,← mul_pow,← mul_pow,mul_left_comm _ (2:K),← mul_pow,mul_sub (k h^2) ((k h)⁻¹^2) H,
      inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 nk)] at e
    dsimp only [V,L]
    linear_combination e
  exact noLineW1e na nl da dd eq

end QSR.Integration.Ord.AxisField.Lower

