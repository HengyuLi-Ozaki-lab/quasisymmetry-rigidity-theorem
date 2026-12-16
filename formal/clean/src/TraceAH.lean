import JetsAH
import MoveAH
import ValueAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem send {x y : K} {a : ResidueField O} (hz : Reduces O (x+y) 0)
    (hy : Reduces O y (-a)) : Reduces O x a := by
  have h := hz.sub hy
  rwa [add_sub_cancel_right,zero_sub,neg_neg] at h

theorem readTerms (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (data : Null2g h O co s v t p q Q n b M)
    (mz : z2g h s∈intrinsic h) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    {Z : ResidueField O} (rz : Reduces O (z2g h s) Z) :
    let η := (X h)⁻¹
    let a := realInclusion m.a
    let S := algebraMap ℂ K s
    let T := η*k h^2
    let z := z2g h s
    let P := First2z.P h
    let N := First2x.centre h s
    let V := η*δ P
    let U := η*δ N
    let α := putConstant co (m.a:ℂ)
    let σ' := putConstant co s
    let L := σ'/t^2
    let J := α*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/σ'
    Reduces O (termP a T P S z V (η*δ V) N U (η*δ U)/η)
       (t*σ'*Z*mu n t w L) ∧
    Reduces O (termH a T P S z V (η*δ V) N U (η*δ U)/η)
       (6*α^2*t*Z*(2*qu n t-dm n t w L-(n+4)*mu n t w L)) ∧
    Reduces O (termG a T P S z V (η*δ V) N U (η*δ U)/η)
       (2*t*α^2*σ'*Z*(-6*bu n t w L J -182*mu n t w L+
        40*(dm n t w L+(n+4)*mu n t w L-2*qu n t)+(6*n+56)*qu n t)) := by
  intro η a S T z P N V U α σ' L J
  letI : CharZero (ResidueField O) := co.characteristic
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P := by
    dsimp only [η,P,First2z.P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  obtain ⟨z',rz',_,zt,rf,rj,rd,rg,ri⟩ := ShiftedAH.transfer g face data pole hp hq hn mz
  have ez := rz'.unique rz
  subst z'
  have rp := face.curvature
  rw [hp] at rp
  have ns : σ'≠0 := by
    dsimp only [σ']
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have sq : σ'^2 = -4*α^2 := by
    dsimp only [σ',α]
    rw [←map_pow,data.sq,map_mul,map_neg,map_ofNat,map_pow]
  obtain ⟨cp,ch,cg⟩ := move (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ))
    (co.specialize (m.lam:ℂ)) hw face.speed (co.specialize (r.K₀:ℂ))
    (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 1:ℂ)) (co.specialize (r.p₂ 2:ℂ))
    rp rf rj (co.specialize s) rz rd rg ri
  obtain ⟨vp,vh,vg⟩ := value α (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w t
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ))
    (putConstant co (r.p₂ 2:ℂ)) σ' Z n L J (by linear_combination -zt) sq
    (div_mul_cancel₀ _ ns) (div_mul_cancel₀ _ (pow_ne_zero _ face.nt))
  rw [vp] at cp
  rw [vh] at ch
  rw [vg] at cg
  obtain ⟨dw,σ,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2j r co g hx (as_member hw) face.speed face.nt data.sq mz (as_member rz)
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z P N data.nonzero rfl rfl de
  refine ⟨?_,?_,?_⟩
  · have u := bridgeP2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at u
    unfold Tiny134 at u
    rw [add_div,mul_div_cancel_left₀ _ g.ne] at u
    have u' := send u cp
    change Reduces O (firstP2j a 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))/η) _ at u'
    rw [f,j,zz,gz,iz'] at u'
    exact u'
  · have u := bridgeH2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at u
    unfold Tiny134 at u
    rw [add_div,mul_div_cancel_left₀ _ g.ne] at u
    have u' := send u ch
    change Reduces O (firstH2j a 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))/η) _ at u'
    rw [f,j,zz,gz,iz'] at u'
    exact u'
  · have u := bridgeG2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at u
    unfold Tiny134 at u
    rw [add_div,mul_div_cancel_left₀ _ g.ne] at u
    have u' := send u cg
    change Reduces O (firstG2j a 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))/η) _ at u'
    rw [f,j,zz,gz,iz'] at u'
    exact u'
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
