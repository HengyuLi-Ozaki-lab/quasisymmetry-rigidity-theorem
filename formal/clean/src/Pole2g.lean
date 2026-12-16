import Normalized2g
import DiffHom2g
import PlaceHom2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {p q Q n b M t v c e : ResidueField O} {s : ℂ}

theorem hom_fixed2g (co : ConstantsIn O) (a : Tangent69 h O η)
    (dp : Pair74 h O η 1 p q) (dq : Pair74 h O η 1 q Q) (dn : Pair74 h O η 1 n M)
    (md : eqM2g p n 0 M=0) (flow : eqQ2g p n 0 q Q=0) (obs : eqB2g p n 0 q=0) : q=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let t := q+p^2+2*p
  have hp : Pair74 h O η 1 p (t-p^2-2*p) := by
    convert dp using 1
    unfold t
    ring
  have hn : Pair74 h O η 1 n ((2-p-n)*n) := by
    convert dn using 1
    unfold eqM2g at md
    linear_combination -md/4
  have ht : Pair74 h O η 1 t (2*n*(p+2)-2*(n+p)*t) := by
    have r := (dq.add (dp.times dp)).add (dp.num 2)
    simp only [Nat.cast_ofNat] at r
    unfold t
    unfold eqQ2g at flow
    convert r using 1
    · ring
    · linear_combination -flow/4
  have hb : homB2g p n t=0 := by
    unfold homB2g t
    unfold eqB2g at obs
    linear_combination obs/8
  have hc := nextB2g co a hp hn ht hb hb
  have hd := nextC2g co a hp hn ht hb hc
  obtain ⟨eq,eq'⟩ := hom_elim2g hb hc hd
  by_contra nq
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  exact hom_special2g (transcendentalW2c co a dp nq) eq eq'

theorem pole2g (a : Tangent69 h O (X h)⁻¹) (face : FaceW2 h O co v t p c q e)
    (dq : Pair74 h O (X h)⁻¹ 1 q Q) (r : Null2g h O co s v t p q Q n b M) :
    (z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ns : putConstant co s ≠ 0 := by
    rw [r.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have hf := (co.specialize s).mul face.speed
  constructor
  · constructor
    · intro out
      obtain ⟨w,one,_,sm⟩ := pole_inverse out
      have h0 : Reduces O (z2g h s)⁻¹ 0 := ⟨w,eq_inv_of_mul_eq_one_left one,sm⟩
      exact (r.factor.unique (hf.mul h0)).trans (mul_zero _)
    intro z mem
    have d := r.factor.mul (Reduces.self (⟨_,mem⟩ : O))
    change Reduces O (_ * z2g h s) _ at d
    rw [mul_assoc _ (z2g h s)⁻¹,inv_mul_cancel₀ r.nonzero,mul_one,z,zero_mul] at d
    exact mul_ne_zero ns face.nt (hf.unique d)
  intro z
  subst b
  have q0 := hom_fixed2g co a face.dp dq r.dn r.md r.flow r.obs
  rcases r.fixed q0 with ⟨p0,e0,m0⟩|⟨_,_,bad⟩
  · have zn := (mul_eq_zero.mp e0.symm).resolve_left (by norm_num)
    exact ⟨p0,q0,zn,by rw [m0,zn,mul_zero]⟩
  · norm_num at bad

end QSR.Integration.Ord.AxisField.Lower
