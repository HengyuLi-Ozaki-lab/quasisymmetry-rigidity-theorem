import ShapeAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open OriginAG

noncomputable def liftJet (h : Ready u m) (s : ℂ) (σ : ℕ → K) :=
  let η := (X h)⁻¹
  let P := First2z.P h
  let q := D η P
  let N := centre h s
  let M := D η N
  chartSlots σ (algebraMap ℂ K s) (η*k h^2) (originA h s) (z2g h s)⁻¹
    P q (D η q) N M (D η M)

structure Physical (h : Ready u m) (s : ℂ) (O : ValuationSubring K)
    (r : Remaining) (σ : ℕ → K) : Prop where
  old : FitsAG h O r (X h)⁻¹ σ
  id₀ : σ 0=algebraMap ℂ K (s/(2*(m.a:ℂ)))
  law : let η := (X h)⁻¹
        let P := First2z.P h
        let q := D η P
        let N := centre h s
        let M := D η N
        Laws σ η (algebraMap ℂ K s) (η*k h^2) (originA h s) (z2g h s)⁻¹
          P q (D η q) N M (D η M)
  rawP : Tiny134 O ((X h)⁻¹^2) (scaledRawP.eval σ)
  rawH : Tiny134 O ((X h)⁻¹^2) (scaledRawH.eval σ)
  rawG : Tiny134 O ((X h)⁻¹^2) (scaledRawG.eval σ)

theorem dataOf (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M)
    (a : Chart h O s) : ∃ σ, Physical h s O r σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let z := z2g h s
  let S := algebraMap ℂ K s
  let T := η*k h^2
  let N := centre h s
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have nS : S≠0 := (co.specialize s).nonzero ns
  have nT : T≠0 := face.speed.nonzero face.nt
  have sz : Reduces O z⁻¹ 0 := by
    have dz : Reduces O (S*T*z⁻¹) 0 := a.redE
    have hi := ((co.specialize s).inv ns).mul (face.speed.inv face.nt)
    have rr : Reduces O ((S⁻¹*T⁻¹)*(S*T*z⁻¹)) 0 := by
      convert hi.mul dz using 1 <;> simp
    rw [←mul_inv,inv_mul_cancel_left₀ (mul_ne_zero nS nT)] at rr
    exact rr
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,First2z.P]
    rw [Derivation.leibniz_inv,smul_eq_mul];ring
  obtain ⟨_,σ,C,e10,e11,e12,es,e9,e13,e15,e16,e17,e18,id0,id19⟩ :=
    prepareMore r co g hx (as_member hw) face.speed face.nt data.sq mz data.nonzero a.redA sz
  obtain ⟨f,j,zz,gz,iz⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de
  change σ 11=η^3*δ (δ (X h)) at e11
  change σ 12=η^4*δ (δ (δ (X h))) at e12
  change σ 16=z⁻¹*η*δ z at e16
  change σ 17=z⁻¹*η^2*δ (δ z) at e17
  change σ 18=z⁻¹*η^3*δ (δ (δ z)) at e18
  rw [f] at e11
  rw [j] at e12
  rw [mul_assoc,zz,inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e16
  rw [mul_assoc,gz,inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e17
  rw [mul_assoc,iz,inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e18
  have dt : η*δ T=(2-P h)*T := by
    have nk := inc_ne (curvature_nonzero h)
    have dk : η*δ (k h) = k h := by
      unfold X at hx
      rw [←mul_div_assoc] at hx
      exact (div_eq_one_iff_eq nk).mp hx
    unfold T
    simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*dk
  have dz : D η z⁻¹=(P h-N)*z⁻¹ := by
    rw [D_inv,show D η z=z*(N-P h) from zz]
    have nz : z≠0 := data.nonzero
    field_simp
    <;> ring
  rw [signForm2j_eval] at es
  have old : Old σ S T (originA h s) z⁻¹ (P h)
      (D η (P h)) (D η (D η (P h))) N (D η N) (D η (D η N)) :=
    ⟨es,C.t,e9,e13,e15,e10,e11,e12,e16,e17,e18⟩
  refine ⟨σ,C,id0,?_,?_,?_,?_⟩
  · refine ⟨old,nS,nT,?_,?_,?_,D_const η s,dt,a.dA,dz,rfl,rfl,rfl,rfl⟩
    · rw [←old.amp,←old.inv];exact C.at9
    · intro j hj hj1
      interval_cases j
      · rw [id0];exact D_const _ _
      · exact False.elim (hj1 rfl)
      · rw [C.a];exact D_const _ _
      · rw [C.b];exact D_const _ _
      · rw [C.lam];exact D_const _ _
      · rw [C.c5];exact D_const _ _
      · rw [C.c6];exact D_const _ _
      · rw [C.c7];exact D_const _ _
      · rw [C.c8];exact D_const _ _
    · rw [C.w,id19];rfl
  · have q := tinyP2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed)
    rw [weightP2j] at q
    rw [scaledRawP_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,
          C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
    exact q
  · have q := tinyH2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed)
    rw [weightH2j] at q
    rw [scaledRawH_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,
          C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
    exact q
  · have q := tinyG2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed)
    rw [weightG2j] at q
    rw [scaledRawG_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,
          C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
    exact q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
