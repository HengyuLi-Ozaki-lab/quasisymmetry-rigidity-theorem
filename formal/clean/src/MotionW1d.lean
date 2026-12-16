import EigenW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u₀ m} {O : ValuationSubring K} {η : K}

theorem motionW1d (h : Ready u₀ m)
    (dk : δ (k h) ≠ 0) (co : ConstantsIn O)
    (du : δ (k h^3*(δ (j h)/δ (k h)))=0)
    {y z u κ σ : ResidueField O}
    (ry : Reduces O (((δ (k h))⁻¹)^2*(k h*δ^[2] (k h))) y)
    (rz : Reduces O (((δ (k h))⁻¹)^3*(k h^2*δ^[3] (k h))) z)
    (ru : Reduces O (k h^3*(δ (j h)/δ (k h))) u)
    (rk : Reduces O (k h) κ) (rj : Reduces O (j h) σ) (zz : z= -y^2+7*y-5) :
    let η := k h*(δ (k h))⁻¹
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let J := 2*κ^2*σ+u
    EigW1d h O η 0 a ∧ EigW1d h O η 0 u ∧ EigW1d h O η 2 J ∧
    EigW1d h O η 4 (a^2*J^2+4*a*b*κ^4) ∧
    EigW1d h O η (-(3*y-5)) (y-1) ∧ EigW1d h O η (-(3*y-5)-2) (3*y-5) := by
  intro η a b J
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  let ε := (δ (k h))⁻¹
  let U := k h^3*(δ (j h)/δ (k h))
  let Y := ε^2*(k h*δ (δ (k h)))
  let Z := ε^3*(k h^2*δ (δ (δ (k h))))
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
  have dj : η*δ (2*k h^2*j h+U) = 2*(2*k h^2*j h+U) := by
    change δ U=0 at du
    rw [map_add,du,add_zero,Derivation.leibniz,Derivation.leibniz,derivative_numeral δ 2,
      Derivation.leibniz_pow]
    simp only [nsmul_eq_mul,smul_eq_mul,zero_mul,mul_zero,add_zero,Nat.cast_ofNat,show 2-1=1 by decide]
    unfold U
    rw [div_eq_inv_mul]
    change (k h*ε)*_ = 2*(2*k h^2*j h+k h^3*(ε*δ (j h)))
    linear_combination 4*k h^2*j h*unit
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have mx := intrinsic_stable h _ mk
  have mu : U ∈ intrinsic h := mul_mem (pow_mem mk 3) (div_mem (intrinsic_stable h _ mj) mx)
  have my : Y ∈ intrinsic h := mul_mem (pow_mem (inv_mem mx) 2) (mul_mem mk (intrinsic_stable h _ mx))
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ry' : Reduces O (η*δ Y) (y+z-2*y^2) := by
    rw [dy]
    exact (ry.add rz).sub (two.mul (ry.pow 2))
  have py : Pair74 h O η 1 y (y+z-2*y^2) :=
    ⟨Y,my,by rw [one_mul];exact ry,by rw [one_mul];exact ry'⟩
  have pk : EigW1d h O η 1 κ := by
    refine ⟨k h,mk,by rw [one_mul]; exact rk,?_⟩
    change Reduces O (1*(k h*ε)*δ (k h)) _
    rwa [one_mul,one_mul,mul_assoc,unit,mul_one]
  have pj : EigW1d h O η 2 J := by
    have rJ := ((two.mul (rk.pow 2)).mul rj).add ru
    refine ⟨2*k h^2*j h+U,add_mem (mul_mem (mul_mem (natCast_mem _ 2) (pow_mem mk 2)) mj) mu,
      by rw [one_mul];exact rJ,?_⟩
    rw [one_mul,dj]
    exact two.mul rJ
  have pu : EigW1d h O η 0 u := by
    refine ⟨U,mu,by rw [one_mul];exact ru,?_⟩
    change δ U=0 at du
    rw [du,mul_zero,zero_mul]
    exact Reduces.zero O
  have fix (c : ℂ) : EigW1d h O η 0 (putConstant co c) := by
    unfold EigW1d
    rw [zero_mul]
    exact Pair74.cst co _
  have pa := fix (m.a:ℂ)
  have pb := fix (m.b:ℂ)
  have pn : EigW1d h O η 4 (a^2*J^2+4*a*b*κ^4) := by
    rw [pow_two,pow_two,show κ^4=(κ*κ)*(κ*κ) by ring]
    have p4 := pk.product pk rfl
    apply EigW1d.plus
    · exact (pa.product pa rfl).product (pj.product pj rfl) (by ring)
    have a4 : EigW1d h O η 0 (4*a) := by simpa only [Nat.cast_ofNat] using pa.n 4
    exact (a4.product pb rfl).product (p4.product p4 rfl) (by ring)
  refine ⟨pa,pu,pj,pn,?_,?_⟩
  · have c1 : Pair74 h O η 1 1 0 := by simpa only [map_one] using
      (Pair74.cst (h:=h) (η:=η) co 1)
    unfold EigW1d
    convert py.add (negPair74 c1) using 1 <;> simp [zz] <;> ring
  · have c5 : Pair74 h O η 1 5 0 := by simpa only [map_ofNat] using
      (Pair74.cst (h:=h) (η:=η) co 5)
    unfold EigW1d
    convert (py.num 3).add (negPair74 c5) using 1 <;> simp [zz] <;> ring

end QSR.Integration.Ord.AxisField.Lower
