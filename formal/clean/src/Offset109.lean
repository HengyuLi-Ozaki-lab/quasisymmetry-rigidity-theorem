import Assembly108
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

private theorem shift109 {Z ρ : K} (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (Y : K) :
    ρ*δ (Y/Z)+Y/Z=ρ*δ Y/Z := by
  rw [deriv_div δ _ _ nz]
  field_simp [nz]
  linear_combination -(Y*Z^2)*clock

private theorem differentiate109 {Z J A ρ T X W a C : K} (nz : Z ≠ 0)
    (clock : ρ*δ Z=Z) (dj : ρ*δ J=T*J) (da : δ a = 0) (dc : δ C=0) (dA : δ A= -2*X*A) :
    let N := 1+J/Z-a*W/Z+C*A/Z
    ρ*δ N+N-1 = T*(J/Z)-ρ*(a*δ W/Z)-2*ρ*((A*X)*(C/Z)) := by
  intro N
  have first := shift109 nz clock J
  have mid := shift109 nz clock (a*W)
  have last := shift109 nz clock (C*A)
  rw [dj] at first
  rw [Derivation.leibniz,da,smul_zero,add_zero,smul_eq_mul] at mid
  rw [Derivation.leibniz,dc,smul_zero,add_zero,smul_eq_mul,dA] at last
  unfold N
  rw [map_add,map_sub,map_add,Derivation.map_one_eq_zero]
  linear_combination first - mid + last

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem offset109 {co : ConstantsIn O} {v b d w e t : ResidueField O} {i : ℂ} {σ : K}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let c := algebraMap ℂ K i*a^2*A/Z
    let N := 1+J/Z-a*W h/Z+c
    Reduces O (E/σ) e → Reduces O (T/σ) t →
    N ∈ intrinsic h ∧ Reduces O N 1 ∧ Reduces O ((ρ*δ N+N-1)/σ) 0 := by
  intro a A Z J ρ E T c N re rt
  clear sm
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let C := algebraMap ℂ K i*a^2
  obtain ⟨_,_,nb,nx₀,nd,hb,_,mz,mj,_,nz,nj,rz,rj,_,rate,_⟩ := chart
  have ma : a ∈ intrinsic h := (intrinsic h).algebraMap_mem (m.a:ℂ)
  have mA : A ∈ intrinsic h :=
    pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 2
  have mC : C ∈ intrinsic h := mul_mem ((intrinsic h).algebraMap_mem i) (pow_mem ma 2)
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have mw : W h ∈ intrinsic h := low (first_coords h).2.1
  refine ⟨add_mem (sub_mem (add_mem (one_mem _) (div_mem mj mz))
    (div_mem (mul_mem ma mw) mz)) (div_mem (mul_mem mC mA) mz),?_⟩
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have rC := (co.specialize i).mul (ra.pow 2)
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have unit := mul_ne_zero two_ne_zero nx₀
  change Reduces O (A*Z) _ at rz
  change Reduces O (A*J) _ at rj
  have iz : Reduces O (1/Z) 0 := by
    have q := ((rA.mul (Reduces.one O)).div rz unit)
    rwa [mul_div_mul_left _ _ nA,zero_mul,zero_div] at q
  have jz := rj.div rz unit
  rw [mul_div_mul_left _ _ nA,zero_div] at jz
  constructor
  · have q := (((Reduces.one O).add jz).sub ((ra.mul hw).mul iz)).add ((rC.mul rA).mul iz)
    simp only [add_zero,mul_zero,sub_zero] at q
    convert q using 1
    unfold N c
    ring
  have dw : δ (W h) ∈ O := by
    have jm := slots81 h r co st tan hw hu nx hb nb 23 (by decide)
    change (k h)⁻¹^0 * η^0 * δ^[1] (j h) ∈ O at jm
    rw [pow_zero,pow_zero,one_mul,one_mul] at jm
    change δ^[1] (W h) ∈ O
    rw [← scaled_rates68]
    exact O.mul_mem _ _ (co _) jm
  have rx := hb.inv nb
  rw [inv_div,div_inv_eq_mul] at rx
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have sr : Reduces O (ρ/σ) 0 := by
    have q := (re.mul (two.mul ra)).mul iz
    rw [mul_zero] at q
    unfold E at q
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero na)] at q
    convert q using 1
    rw [div_mul_eq_mul_div,mul_assoc ρ,mul_one_div,div_self (show Z ≠ 0 from nz),mul_one]
  have dZ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have dj : ρ*δ J=T*J := (div_mul_cancel₀ _ nj).symm
  have da : δ a = 0 := Derivation.map_algebraMap δ (m.a:ℂ)
  have dc : δ C = 0 := by
    have q := Derivation.map_algebraMap δ (i*(m.a:ℂ)^2)
    rw [map_mul,map_pow] at q
    exact q
  have dA : δ A = -2*X h*A := by
    unfold A X
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
    ring
  have law : ρ*δ N+N-1 = T*(J/Z)-ρ*(a*δ (W h)/Z)-2*ρ*((A*X h)*(C/Z)) :=
    differentiate109 nz (div_mul_cancel₀ _ dZ) dj da dc dA
  have rw' := Reduces.self (⟨_,dw⟩ : O)
  have q := ((rt.mul jz).sub (sr.mul ((ra.mul rw').mul iz))).sub
    ((two.mul sr).mul (rx.mul (rC.mul iz)))
  rw [mul_zero,zero_mul,sub_zero,mul_zero,zero_mul,sub_zero] at q
  rw [law]
  convert q using 1
  dsimp only [A,C]
  ring

end QSR.Integration.Ord.AxisField.Lower

