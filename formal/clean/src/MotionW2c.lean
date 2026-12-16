import ReduceW2c
import DerivativeW2c
import SelectW2c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {r c e p q z : ResidueField O}

theorem transcendentalW2c (co : ConstantsIn O) (g : Tangent69 h O η)
    {v d : ResidueField O} (hd : Pair74 h O η 1 v d) (nd : d ≠ 0) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    Transcendental ℂ v := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have z0 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {v})
  have mem := IntermediateField.mem_adjoin_simple_self ℂ v
  rw [z0] at mem
  obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp mem
  apply nd
  have const := Pair74.cst (h:=h) (η:=η) co u
  change putConstant co u=v at hu
  rw [hu] at const
  exact hd.unique79 g const

private theorem rate_uniqueW2c (co : ConstantsIn O) (g : Tangent69 h O η)
    (nr : r≠0) (nn : 1+r≠0) (dc : Pair74 h O η 1 c e)
    (dr : Pair74 h O η 1 r (2*r*c*(1+r)))
    (phi : r*(c^2+4*c+2)-2=0) : e= -c*(c+2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have h2 : Pair74 h O η 1 2 0 := by
    simpa only [map_ofNat] using Pair74.cst (h:=h) (η:=η) co (2:ℂ)
  have w := (dr.times (((dc.times dc).add (dc.num 4)).add h2)).add (negPair74 h2)
  simp only [Nat.cast_ofNat] at w
  have e0 := w.zero g (by linear_combination phi)
  have nc : c+2≠0 := by
    intro n
    have eq : c= -2 := by linear_combination n
    rw [eq] at phi
    apply nn
    linear_combination -phi/2
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (_ : 2*r*(c+2)*(e- -c*(c+2))=0)).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero nr) nc)
  linear_combination e0-2*r*c*phi

theorem classifyW2c (co : ConstantsIn O) (g : Tangent69 h O η)
    (a : ℂ) (na : a ≠ 0) (ratio : z^2=(putConstant co a)^2*r)
    (nr : r ≠ 0) (nn : 1+r ≠ 0)
    (dz : Pair74 h O η 1 z (z*(c-p))) (dc : Pair74 h O η 1 c e)
    (mv : c≠p) (hp : p+r*c=0)
    (rad : radialW2b (putConstant co a) z p c q e=0)
    (root : quadraticW2b (putConstant co a) z p c q=0)
    (lin : leadW2b (putConstant co a) z p c*q+freeW2b (putConstant co a) z p c=0) :
    r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have na' := (map_ne_zero (putConstant co)).mpr na
  have dr : Pair74 h O η 1 r (2*r*(c-p)) := by
    have k := Pair74.cst (h:=h) (η:=η) co ((a^2)⁻¹)
    rw [map_inv₀,map_pow] at k
    have d := k.times (dz.times dz)
    rw [show z*z=(putConstant co a)^2*r by rw [← sq];exact ratio,
      inv_mul_cancel_left₀ (pow_ne_zero 2 na')] at d
    convert d using 1
    field_simp
    linear_combination -2*(c-p)*ratio
  have tr : Transcendental ℂ r := transcendentalW2c co g dr
    (mul_ne_zero (mul_ne_zero two_ne_zero nr) (sub_ne_zero.mpr mv))
  rw [show 2*r*(c-p)=2*r*c*(1+r) by linear_combination -2*r*hp] at dr
  obtain ⟨s,l,f⟩ := selectW2c na' ratio nn hp rad root lin
  have phi : r*(c^2+4*c+2)-2=0 := by
    apply (mul_eq_zero.mp f).resolve_right
    intro x
    exact specialW2c tr x (residualW2c s l (aux_derivativeW2c co g dr dc x))
  have rate := rate_uniqueW2c co g nr nn dc dr phi
  refine ⟨sub_eq_zero.mp phi,rate,?_⟩
  linear_combination s-r*rate

end QSR.Integration.Ord.AxisField.Lower

