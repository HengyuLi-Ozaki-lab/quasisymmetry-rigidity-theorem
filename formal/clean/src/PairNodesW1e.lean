import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B₀ Ψ}
    {h : Ready u₀ mark} {O : ValuationSubring K} {η : K}

theorem derivYW1e (h : Ready u₀ mark) (dk : δ (k h) ≠ 0) (co : ConstantsIn O)
    {y z t : ResidueField O}
    (ry : Reduces O (((δ (k h))⁻¹)^2*(k h*δ^[2] (k h))) y)
    (rz : Reduces O (((δ (k h))⁻¹)^3*(k h^2*δ^[3] (k h))) z)
    (rt : Reduces O (((δ (k h))⁻¹)^4*(k h^3*δ^[4] (k h))) t) :
    let η := k h*(δ (k h))⁻¹
    Pair74 h O η 1 y (y+z-2*y^2) ∧ Pair74 h O η 1 z (2*z+t-3*y*z) := by
  intro η
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  let ε := (δ (k h))⁻¹
  let Y := ε^2*(k h*δ (δ (k h)))
  let Z := ε^3*(k h^2*δ (δ (δ (k h))))
  let T := ε^4*(k h^3*δ (δ (δ (δ (k h)))))
  have unit : ε*δ (k h)=1 := inv_mul_cancel₀ dk
  have de : δ ε= -ε^2*δ (δ (k h)) := by
    have d := congrArg δ unit
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at d
    linear_combination ε*d-δ ε*unit
  have dy : η*δ Y = Y+Z-2*Y^2 := by
    unfold Y Z
    change (k h*ε)*δ _ = _
    simp only [Derivation.leibniz,Derivation.leibniz_pow,de,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 by decide]
    linear_combination ε^2*(k h*δ (δ (k h)))*unit
  have dz : η*δ Z = 2*Z+T-3*Y*Z := by
    unfold Y Z T
    change (k h*ε)*δ _ = _
    simp only [Derivation.leibniz,Derivation.leibniz_pow,de,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 by decide,show 3-1=2 by decide]
    linear_combination 2*ε^3*(k h^2*δ (δ (δ (k h))))*unit
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have mx := intrinsic_stable h _ mk
  have ma := intrinsic_stable h _ mx
  have my : Y ∈ intrinsic h := mul_mem (pow_mem (inv_mem mx) 2) (mul_mem mk ma)
  have mz : Z ∈ intrinsic h := mul_mem (pow_mem (inv_mem mx) 3)
    (mul_mem (pow_mem mk 2) (intrinsic_stable h _ ma))
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  refine ⟨⟨Y,my,by rw [one_mul];exact ry,?_⟩,⟨Z,mz,by rw [one_mul];exact rz,?_⟩⟩
  · rw [one_mul,dy]
    exact (ry.add rz).sub (two.mul (ry.pow 2))
  · rw [one_mul,dz]
    exact ((two.mul rz).add rt).sub ((three.mul ry).mul rz)

theorem derivUW1e (h : Ready u₀ mark) (dk : δ (k h) ≠ 0)
    {x : K} (mx : x ∈ intrinsic h) (n : ℕ) {u d : ResidueField O}
    (ru : Reduces O (k h^n*x) u)
    (rd : Reduces O (k h^(n+1)*(δ x/δ (k h))) d) :
    Pair74 h O (k h*(δ (k h))⁻¹) 1 u (n*u+d) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have rn : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have step : k h*(δ (k h))⁻¹ *δ (k h ^ n * x) =
      n*(k h^n*x)+k h^(n+1)*(δ x/δ (k h)) := by
    rw [Derivation.leibniz,Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,div_eq_mul_inv]
    have unit := inv_mul_cancel₀ dk
    cases n with
    | zero => simp; ring
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ _ (n+1),pow_succ _ n]
      linear_combination ((n+1:ℕ):K)*k h^n*k h*x*unit
  refine ⟨k h^n*x,mul_mem (pow_mem mk n) mx,by rw [one_mul];exact ru,?_⟩
  rw [one_mul,step]
  exact (rn.mul ru).add rd

end QSR.Integration.Ord.AxisField.Lower

