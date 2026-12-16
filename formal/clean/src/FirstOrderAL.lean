import CloseAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


def FirstOrder (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) (s : ℂ)
    (r : Remaining) (n t w : ResidueField O) : Prop :=
  let η := (X h)⁻¹
  let d := First2x.shift h s
  let L := putConstant co s/t^2
  let J := putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s
  ∃ ξ : ResidueField O,
    Reduces O (Ratio h s/η) ξ ∧
    Reduces O (d/η) (4*n^2*ξ) ∧
    Reduces O ((P h+2)/η) (ax n t w L J-6*n*ξ) ∧
    Reduces O ((η*δ (P h))/η) (ay n t w L J-12*n*ξ) ∧
    Reduces O (η*δ (d/η)) ((2-n)*(4*n^2*ξ)-mu n t w L)

theorem motion {η d P E z : K} (ne : η ≠ 0) (de : δ η = -P) (he : d+4*z=E)
    (dd : η*δ d=(2-z)*(d+4*z)-4*(η*δ z)) :
    η*δ (d/η)=(2-z)*(d/η)-eqM2g P z E (η*δ z)/η := by
  unfold eqM2g
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,de,smul_eq_mul,smul_eq_mul,smul_eq_mul,←he]
  rw [show δ d=((2-z)*(d+4*z)-4*(η*δ z))/η from (eq_div_iff ne).mpr ((mul_comm _ _).trans dd)]
  field_simp
  <;> ring

theorem read (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (sharp : Sharp h O co s r n t w) (hr : Ratio h s/(X h)⁻¹ ∈ O) :
    FirstOrder h O co s r n t w := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let z := z2g h s
  let E := algebraMap ℂ K s*(η*k h^2)*z⁻¹
  let N := centre h s
  let d := First2x.shift h s
  let R := Ratio h s
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de
  have he : d+4*N=E := sub_add_cancel _ _
  have dd : η*δ d=(2-N)*(d+4*N)-4*(η*δ N) := by
    rw [he]
    change η*δ (E-4*N)=_
    rw [map_sub,Derivation.leibniz δ (4:K) N,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral δ 4]
    linear_combination dE
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have twelve : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have many : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have rz : Reduces O N n := data.rate
  have dr : 4*N^2*R=d := mul_div_cancel₀ _ ((four.mul (rz.pow 2)).nonzero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  let ξ := residue O (⟨_,hr⟩ : O)
  have rr : Reduces O (R/η) ξ := Reduces.self (⟨_,hr⟩ : O)
  have rd := (four.mul (rz.pow 2)).mul rr
  rw [←mul_div_assoc,dr] at rd
  have r0 : Reduces O R 0 := by
    have hr₀ := rr.mul g.tiny
    change Reduces O (R/η*η) _ at hr₀
    rw [div_mul_cancel₀ _ (show η≠0 from g.ne),mul_zero] at hr₀
    exact hr₀
  have rp := ((six.neg.mul rz).mul rr).add (((many.mul rz).mul r0).mul rr)
  have rq := ((twelve.neg.mul rz).mul rr).sub ((((many.mul rz).mul (rz.sub two)).mul r0).mul rr)
  have hm := (ShiftedAH.forces r rows st g hw hu face dq data pole hp hq hn).1
  refine ⟨ξ,rr,rd,?_,?_,?_⟩
  · have t₀ := sharp.1.add rp
    convert t₀ using 1
    · change (P h+2)/η = ((P h+2-px N R)/η)+ _
      unfold px
      ring
    · ring
  · have t₀ := sharp.2.1.add rq
    convert t₀ using 1
    · change (η*δ (P h))/η = ((η*δ (P h)-py N R)/η)+ _
      unfold py
      ring
    · ring
  · rw [motion g.ne de he dd]
    exact ((two.sub rz).mul rd).sub hm

end QSR.Integration.Ord.AxisField.Lower.TestAL
