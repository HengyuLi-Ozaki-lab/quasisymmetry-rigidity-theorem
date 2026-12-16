import Peak83
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

noncomputable def eps83 := (2 * realInclusion m.a * X h)⁻¹
noncomputable def beta83 := eps83 h / (k h)⁻¹^2
noncomputable def hz83 (j : ℕ) := 2*realInclusion m.a * eps83 h * (k h)⁻¹ * δ^[j+1] (k h)
noncomputable def vt83 (j : ℕ) := beta83 h * δ^[j+1] (W h)

structure Speed83 (O : ValuationSubring K) (η τ : K) : Prop where
  en : eps83 h ≠ 0
  es : Reduces O (eps83 h) 0
  bs : Reduces O (beta83 h) 0
  tn : τ ≠ 0
  ts : Reduces O τ 0
  gap : Reduces O (η/τ) 0
  rate : τ/eps83 h ∈ O
  horizontal : τ*hz83 h 1 ∈ O
  vertical : τ*vt83 h 1 ∈ O
  pivot : τ/eps83 h=1 ∨ τ*hz83 h 1=1 ∨ τ*vt83 h 1=1
  compare : ∃ y, Reduces O (τ*beta83 h/η) y ∧ Reduces O (τ*vt83 h 1) (y*(-2))

theorem choose_speed83 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (nx : X h ≠ 0) (ng : η ≠ 0)
    (sm : Reduces O (η / (X h)⁻¹) 0)
    (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) 0)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) 0)
    (hp : Reduces O (η*δ (δ (W h))) (-2)) :
    ∃ τ, Speed83 h O η τ := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := 2*realInclusion m.a
  let a' := 2*putConstant co (m.a:ℂ)
  have ra : Reduces O a a' := by
    have q := co.specialize (2*(m.a:ℂ))
    rw [map_mul,map_ofNat,map_mul,map_ofNat] at q
    exact q
  have nc : a' ≠ 0 := mul_ne_zero (by norm_num) ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have na := ra.nonzero nc
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have en : eps83 h ≠ 0 := inv_ne_zero (mul_ne_zero na nx)
  have bs : Reduces O (beta83 h) 0 := by
    have q := (ra.inv nc).mul hb
    rw [mul_zero,← mul_div_assoc,← mul_inv] at q
    exact q
  have es : Reduces O (eps83 h) 0 := by
    have q := bs.mul (st.pow 2)
    rw [beta83,div_mul_cancel₀ _ (pow_ne_zero 2 (inv_ne_zero kn)),zero_mul] at q
    exact q
  have nz : Reduces O (η/eps83 h) 0 := by
    have q := ra.mul sm
    rw [mul_zero,div_inv_eq_mul] at q
    rw [eps83,div_inv_eq_mul]
    convert q using 1
    unfold a
    ring
  have hr : Reduces O (η*hz83 h 1) 0 := by
    convert hd using 1
    change η*(a*((a*X h)⁻¹)*(k h)⁻¹*δ^[2] (k h)) = _
    rw [mul_inv,← mul_assoc a, mul_inv_cancel₀ na]
    ring
  have vr : Reduces O (η*vt83 h 1) 0 := by
    have q := bs.mul hp
    rw [zero_mul,mul_left_comm] at q
    exact q
  obtain ⟨τ,nt,ts,gap,rt,hm,vm,piv⟩ := peak83 en es nz hr vr
  refine ⟨τ,en,es,bs,nt,ts,gap,rt,hm,vm,piv,?_⟩
  have cg : τ*beta83 h/η ∈ O := by
    have np : (-2:ResidueField O) ≠ 0 := by norm_num
    have nn := hp.nonzero np
    have n : δ (δ (W h)) ≠ 0 := right_ne_zero_of_mul nn
    have mem := O.toSubring.mul_mem vm (as_member (hp.inv np))
    change τ*(beta83 h * δ (δ (W h))) * (η*δ (δ (W h)))⁻¹ ∈ O at mem
    rw [← mul_assoc,← div_eq_mul_inv,mul_div_mul_right _ _ n] at mem
    exact mem
  have first := Reduces.self (⟨τ*beta83 h/η,cg⟩ : O)
  refine ⟨_,first,?_⟩
  have q := first.mul hp
  change Reduces O (τ*beta83 h/η*(η*δ (δ (W h)))) _ at q
  rw [← mul_assoc,div_mul_cancel₀ _ ng,mul_assoc] at q
  exact q

end QSR.Integration.Ord.AxisField.Lower
