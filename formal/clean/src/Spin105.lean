import Data105
/-! The sum of the derivative and the value of the rotating correction
is small after division by σ. Only the given bound on E/σ is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000
set_option maxRecDepth 14000

private theorem spin_rate105 {C A Z X ρ : K} (dC : δ C = 0) (dA : δ A = -2*X*A)
    (nZ : Z ≠ 0) (clock : ρ*δ Z = Z) :
    ρ*δ (8*(C*A/Z))+8*(C*A/Z) = -(2*ρ*X)*(8*(C*A/Z)) := by
  have rate : ρ*δ (C*A/Z)+C*A/Z = -(2*ρ*X)*(C*A/Z) := by
    rw [deriv_div δ _ _ nZ,Derivation.leibniz,dC,dA,smul_eq_mul,smul_zero,add_zero]
    field_simp [nZ]
    linear_combination -(C*A*Z^2)*clock
  have eight : δ 8 = 0 := derivative_numeral δ 8
  rw [Derivation.leibniz,eight,smul_zero,add_zero,smul_eq_mul]
  linear_combination 8*rate

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem spin105 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η σ : K} {i : ℂ} {v b d : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (chart : Chart95 h r O co v η i b d)
    (ne : let Z := big95 h i
          let ρ := Z/δ Z
          ρ*Z/(2*realInclusion m.a) ≠ 0)
    (rc : let Z := big95 h i
          let ρ := Z/δ Z
          let E := ρ*Z/(2*realInclusion m.a)
          Reduces O (2*ρ*X h/E) 1)
    (se : let Z := big95 h i
          let ρ := Z/δ Z
          let E := ρ*Z/(2*realInclusion m.a)
          Reduces O (E/σ) 0) :
    let Z := big95 h i
    let ρ := Z/δ Z
    let A := (k h)⁻¹^2
    let c := algebraMap ℂ K i*(realInclusion m.a)^2*A/Z
    8*c ∈ intrinsic h ∧ Reduces O ((ρ*δ (8*c)+8*c)/σ) 0 := by
  intro Z ρ A c
  let E := ρ*Z/(2*realInclusion m.a)
  let C := algebraMap ℂ K i*(realInclusion m.a)^2
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,_,nx,nd,_,_,mZ,_,_,nZ,_,rZ,_,_,rate,_⟩ := chart
  change E ≠ 0 at ne
  change Reduces O (2*ρ*X h/E) 1 at rc
  change Reduces O (E/σ) 0 at se
  have mA : A ∈ intrinsic h :=
    pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 2
  have mC : C ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem i) (pow_mem ((intrinsic h).algebraMap_mem (m.a:ℂ)) 2)
  refine ⟨mul_mem (natCast_mem (intrinsic h) 8) (div_mem (mul_mem mC mA) mZ),?_⟩
  have nz := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have clock : ρ*δ Z = Z := div_mul_cancel₀ _ nz
  have dC : δ C = 0 := by
    have dc := Derivation.map_algebraMap δ (i*(m.a:ℂ)^2)
    rw [map_mul,map_pow] at dc
    exact dc
  have dA : δ A = -2*X h*A := by
    unfold A X
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
    ring
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have rat := (rA.mul rA).div rZ (mul_ne_zero two_ne_zero nx)
  rw [mul_div_mul_left _ _ nA,zero_mul,zero_div] at rat
  have eight : Reduces O (8:K) 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have tiny : Reduces O (8*c) 0 := by
    have q := eight.mul (((co.specialize i).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rat)
    rw [mul_zero,mul_zero] at q
    change Reduces O (8*(C*(A/Z))) 0 at q
    rwa [← mul_div_assoc] at q
  have small := (rc.mul se).neg.mul tiny
  rw [div_mul_div_comm,mul_comm E σ,mul_div_mul_right _ _ ne,mul_zero] at small
  change Reduces O ((ρ*δ (8*(C*A/Z))+8*(C*A/Z))/σ) 0
  rw [spin_rate105 dC dA nZ clock]
  convert small using 1
  unfold c C
  ring

end QSR.Integration.Ord.AxisField.Lower
