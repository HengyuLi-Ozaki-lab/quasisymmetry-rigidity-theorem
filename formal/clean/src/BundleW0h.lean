import CurveW0h
import FieldW0h
import PullW0h
import DiffW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 85000000
set_option maxRecDepth 74000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem noCubic0h (rows : FieldRows h r) (tr : Transcendental ℂ (U h))
    (cb : Cubic0g h r) : False := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨hz,k₀,M,hk,nk,pr,ev,_⟩ := cb
  let S := m.a/k₀^2
  have ns : S ≠ 0 := div_ne_zero m.a_ne (pow_ne_zero _ nk)
  let t := m.lam/S
  let p := k₀^2/S^2
  let q := m.a*m.b/S^2
  have ha : m.a=S*k₀^2 := (div_mul_cancel₀ _ (pow_ne_zero _ nk)).symm
  have hl : m.lam=t*S := (div_mul_cancel₀ _ ns).symm
  have hq : q*S^2-m.a*m.b=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ ns))
  have hp : p*S^2-k₀^2=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ ns))
  have pp : 0 < p := div_pos (sq_pos_of_ne_zero nk) (sq_pos_of_ne_zero ns)
  let R := realInclusion
  let A := R S
  have na : A ≠ 0 := (map_ne_zero _).mpr ns
  let x := U h/A^2-R (cut0h t+(t/2-1))
  let T := x+R (cut0h t)
  let w := W h/A
  let v := δ (U h)/A^3
  let z := δ (δ (U h))/A^4
  have hU' : U h=A^2*(x+R (cut0h t+(t/2-1))) := by
    dsimp only [x]
    rw [sub_add_cancel,mul_div_cancel₀ _ (pow_ne_zero _ na)]
  have tx : Transcendental ℂ x := by
    apply freeAffine0h x (U h) ((S:ℂ)^2) ((cut0h t+(t/2-1):ℝ):ℂ) tr
    rw [map_pow]
    exact hU'
  have hU : U h=A^2*(T+(R t/2-1)) := by
    rw [hU',map_add,map_sub,map_div₀,map_ofNat,map_one,←add_assoc]
  have hW : W h=A*w := (mul_div_cancel₀ _ na).symm
  have hv : δ (U h)=A^3*v := (mul_div_cancel₀ _ (pow_ne_zero _ na)).symm
  have hZ : δ (δ (U h))=A^4*z := (mul_div_cancel₀ _ (pow_ne_zero _ na)).symm
  have cubic := curve0h h hk nk ns ha hl hp ev hU hW
  have law := shear0h h hk nk ha hl hq hU hW
  have da (n : ℕ) : δ (A^n)=0 := by
    dsimp only [A,R]
    rw [←map_pow,deltaR0h]
  have dx : δ x=A*v := by
    have dy := congrArg δ hU'
    rw [Derivation.leibniz,da,map_add,deltaR0h,add_zero,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at dy
    apply mul_left_cancel₀ (pow_ne_zero 2 na)
    rw [←dy,hv];ring
  have dv : δ v=A*z := by
    have dy := congrArg δ hv
    rw [Derivation.leibniz,da,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at dy
    apply mul_left_cancel₀ (pow_ne_zero 3 na)
    rw [←dy,hZ];ring
  have dw : δ w=A*(R (1-q)-2*T-w^2) := by
    have dy := congrArg δ hW
    rw [Derivation.leibniz,deltaR0h,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at dy
    apply mul_left_cancel₀ na
    rw [←dy,law]
    change A^2*(R (1-q)-2*T-w^2)=_
    ring
  have sign : M/S^6=0 → rise0h t p ≤ 0 := by
    intro zero
    rw [zero,map_zero] at cubic
    have nx : x≠0 := by
      intro e
      rw [e] at tx
      exact tx isAlgebraic_zero
    have sq := (mul_eq_zero.mp cubic).resolve_left nx
    obtain ⟨ru,rw⟩ := realCoords0h h
    apply realPair0h (x:=T) (w:=w) _ _ _ sq
    · dsimp only [T,x,A,R]
      rw [map_add,map_sub,map_div₀,map_pow,ru,conjR0h,conjR0h,conjR0h]
    · dsimp only [w,A,R]
      rw [map_div₀,rw,conjR0h]
  obtain ⟨c,row⟩ := fieldRow0h h r rows k₀ S t p q hk nk ns ha hl hz hq hp pr T w v z hU hW hv hZ
  apply pull0h x tx t p q (M/S^6) c pp sign
  exact compose0h x w v z (R (M/S^6)) (R (cut0h t)) (R (1-q)) (R (rise0h t p))
    (R (u0h t p q)) (R (e0h t q)) (R (b0h t p q)) (R c) A na dx dv dw
    (deltaR0h _) (deltaR0h _) (deltaR0h _) (deltaR0h _) cubic row

end QSR.Integration.Ord.AxisField.Lower
