import Pole2g
import DiffTan2g
import PlaceTan2g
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

theorem tan_variable2g (co : ConstantsIn O) (a : Tangent69 h O η)
    (dp : Pair74 h O η 1 p q) (dq : Pair74 h O η 1 q Q) (dn : Pair74 h O η 1 n M)
    (md : eqM2g p n (4*n) M=0) (flow : eqQ2g p n (4*n) q Q=0)
    (obs : eqB2g p n (4*n) q=0) (nq : q≠0) :
    (n=p+2 ∧ q= -p*(p+2)) ∨ (n=2*(p+2) ∧ q= -2*(p+1)*(p+2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let t := q+p^2+2*p
  have hp : Pair74 h O η 1 p (t-p^2-2*p) := by
    convert dp using 1
    unfold t
    ring
  have hn : Pair74 h O η 1 n ((2-n)*n) := by
    convert dn using 1
    unfold eqM2g at md
    linear_combination -md/4
  have ht : Pair74 h O η 1 t (-(n+2*p)*t) := by
    have r := (dq.add (dp.times dp)).add (dp.num 2)
    simp only [Nat.cast_ofNat] at r
    unfold t
    unfold eqQ2g at flow
    convert r using 1
    · ring
    · linear_combination -flow/4
  have hb : tanB2g p n t=0 := by
    unfold tanB2g t
    unfold eqB2g at obs
    linear_combination obs/4
  have hc := tanNextB2g co a hp hn ht hb hb
  have hd := tanNextC2g co a hp hn ht hb hc
  obtain ⟨eq,eq'⟩ := tan_elim2g hb hc hd
  have van : (p+2)*(n-p-2)*(n-2*p-4)=0 := by
    by_contra non
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    exact tan_special2g (transcendentalW2c co a dp nq)
      ((mul_eq_zero.mp eq).resolve_left non) ((mul_eq_zero.mp eq').resolve_left non)
  have two := num2g (h:=h) (η:=η) co 2
  simp only [Nat.cast_ofNat] at two
  have pp := dp.add two
  rw [add_zero] at pp
  rcases mul_eq_zero.mp van with h0|h0
  · rcases mul_eq_zero.mp h0 with p0|n0
    · exact False.elim (nq (pp.zero a p0))
    left
    have ne : n=p+2 := by linear_combination n0
    rw [ne] at hn
    exact ⟨ne,by linear_combination pp.unique79 a hn⟩
  right
  have ne : n=2*(p+2) := by linear_combination h0
  rw [ne] at hn
  have z := (two.times pp).unique79 a hn
  exact ⟨ne,by linear_combination z/2⟩

theorem tangent2g (a : Tangent69 h O (X h)⁻¹) (face : FaceW2 h O co v t p c q e)
    (dq : Pair74 h O (X h)⁻¹ 1 q Q) (r : Null2g h O co s v t p q Q n b M) :
    Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
    (b=4*n → q≠0 →
      (n=p+2 ∧ q= -p*(p+2)) ∨ (n=2*(p+2) ∧ q= -2*(p+1)*(p+2))) := by
  constructor
  · have h0 := r.db.add (negPair74 (r.dn.num 4))
    simp only [Nat.cast_ofNat] at h0
    have u := r.md
    unfold eqM2g at u
    convert h0 using 1
    · ring
    · linear_combination u
  intro eb nq
  subst b
  exact tan_variable2g co a face.dp dq r.dn r.md r.flow r.obs nq

end QSR.Integration.Ord.AxisField.Lower
