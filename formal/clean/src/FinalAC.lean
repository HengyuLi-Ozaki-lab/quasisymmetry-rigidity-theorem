import RootAC
import LiftAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAC
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
    {D : Derivation ℂ F F} {w y q : F} {n j : ℕ} {C H : ℂ}

theorem noTransport (tr : Transcendental ℂ w)
    (alg : ∀ P : IntermediateField ℂ F, w∈P → ∀ x : F, IsAlgebraic P x)
    (nq : q≠0) (nn : n≠0) (nc : C≠0) (eh : 3*H-2=0)
    (dw : D w= -algebraMap ℂ F C-w^2)
    (dy : D y=gradY (algebraMap ℂ F C) (algebraMap ℂ F H) w y)
    (dq : D q=q*((n:F)*y-(j:F)*(algebraMap ℂ F H*w))) : False := by
  obtain ⟨A,eq⟩ := IsAlgClosed.exists_pow_nat_eq (-C) (n:=2) (by decide)
  have na : A≠0 := by intro e;rw [e,zero_pow (by decide : 2≠0)] at eq;exact neg_ne_zero.mpr nc eq.symm
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => w) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨V,lo,t⟩ := place_center ind (fun _ => A)
  change ConstantsIn V at lo
  letI : CharZero (ResidueField V) := lo.characteristic
  have rw : Reduces V w (putConstant lo A) := lo.shift (t ())
  let a := algebraMap ℂ F A
  let s := w-a
  let μ := algebraMap ℂ F ((2*A)⁻¹)
  have sn : s≠0 := by
    intro e
    have k := sub_eq_zero.mp e
    rw [k] at tr
    exact tr (isAlgebraic_algebraMap A)
  have rs : Reduces V s 0 := by
    have r := rw.sub (lo.specialize A)
    rwa [sub_self] at r
  have ds : D s= -(w+a)*s := by
    have e : a^2= -algebraMap ℂ F C := by unfold a;rw [←map_pow,eq,map_neg]
    unfold s a
    rw [map_sub,Derivation.map_algebraMap,sub_zero,dw]
    unfold a at e
    linear_combination -e
  have rt : Reduces V (μ*D s/s) (-1) := by
    have u := (lo.specialize ((2*A)⁻¹)).mul (rw.add (lo.specialize A)).neg
    rw [ds,←mul_assoc,mul_div_cancel_right₀ _ sn]
    have e : (2*A)⁻¹* -(A+A)= -1 := by
      rw [←two_mul,mul_neg,inv_mul_cancel₀ (mul_ne_zero (by norm_num) na)]
    rwa [←map_add,←map_neg,←map_mul,e,map_neg,map_one] at u
  let P := (IntermediateField.adjoin (⊥ : IntermediateField ℂ F) {s}).restrictScalars ℂ
  have ms : s∈P := IntermediateField.mem_adjoin_simple_self (⊥ : IntermediateField ℂ F) s
  have mw : w∈P := by
    have h := add_mem ms (P.algebraMap_mem A)
    exact (show s+a=w from sub_add_cancel w a) ▸ (show s+a∈P from h)
  obtain ⟨z,b⟩ := extension_log (μ:=μ) (D:=D) (L:=P) lo sn rs rfl (alg P mw) rt
  exact root lo na eq eh nq nn rw dy dq z (b q nq)

theorem noSlow (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (fin : CurvatureTwo h)
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (sm : Reduces O (torque h/k h) 0) : torque h∈O := by
  by_contra mt
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨L,D,w,y,q,n,j,C,H,tr,alg,nq,nn,nc,eh,dw,dy,dq⟩ :=
    arrange r rows tw sel fin prev base st g sm mt co
  exact noTransport (D:=D) (w:=w) (q:=q) (y:=y) (n:=n) (j:=j) (C:=C) (H:=H) tr alg nq nn nc eh dw dy dq

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
