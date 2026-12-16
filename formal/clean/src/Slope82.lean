import Assembly81

/-! Differentiate the first-order displacement relation by comparing
two lifts with the same weight σ⁻¹. The weight is never differentiated. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η σ : K}

private theorem scale_pair82 (co : ConstantsIn O) (g : Tangent69 h O η)
    (sm : Reduces O (η*X h) 0) (hl : Reduces O (δ η) 0) {E : ResidueField O}
    (he : Reduces O (η / (k h)⁻¹^2 / σ) (putConstant co (m.a:ℂ)*E)) :
    Pair74 h O η σ⁻¹ E 0 := by
  rw [inv_pow,div_inv_eq_mul,div_eq_mul_inv,mul_comm _ σ⁻¹] at he
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have ae : Pair74 h O η σ⁻¹ (putConstant co (m.a:ℂ)*E) 0 := by
    refine ⟨_,mul_mem g.inside (pow_mem mk 2),he,?_⟩
    have red := (hl.add (sm.add sm)).mul he
    simp only [add_zero,zero_mul] at red
    convert red using 1
    have dk : X h*k h = δ (k h) := div_mul_cancel₀ _ nk
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
      nsmul_eq_mul,smul_eq_mul]
    simp only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    rw [← dk]
    ring
  have ne : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have out := (Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)⁻¹)).times ae
  rwa [map_inv₀,inv_mul_cancel_left₀ ne,mul_zero,mul_zero,add_zero] at out

private theorem hor_pair82 (g : Tangent69 h O η)
    (sm : Reduces O (η*X h) 0) (hl : Reduces O (δ η) 0) {d₂ d₃ : ResidueField O}
    (h₂ : Reduces O (η^2*hor81 h 2/σ) d₂)
    (h₃ : Reduces O (η^3*hor81 h 3/σ) d₃) :
    Pair74 h O η σ⁻¹ d₂ d₃ := by
  let v := 2*realInclusion m.a*(k h)⁻¹^3
  have mv : v ∈ intrinsic h :=
    mul_mem (mul_mem (natCast_mem (intrinsic h) 2) ((intrinsic h).algebraMap_mem _))
      (pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 3)
  have dv : δ v = -3*X h*v := by
    have dc : δ (2*realInclusion m.a) = 0 := by
      have h₀ := Derivation.map_algebraMap δ (2*(m.a:ℂ))
      rw [map_mul,map_ofNat] at h₀
      exact h₀
    unfold v X
    rw [Derivation.leibniz,dc,Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 from rfl,div_eq_mul_inv]
    ring
  have dh : δ (hor81 h 2) = hor81 h 3 - 3*X h*hor81 h 2 := by
    change δ (v*δ^[3] (k h)) = v*δ (δ^[3] (k h)) - 3*X h*(v*δ^[3] (k h))
    rw [Derivation.leibniz,dv,smul_eq_mul,smul_eq_mul]
    ring
  rw [div_eq_mul_inv,mul_comm _ σ⁻¹] at h₂ h₃
  have m₂ : hor81 h 2 ∈ intrinsic h := mul_mem mv (seeds δ (k h) (j h) 3).1
  refine ⟨_,mul_mem (pow_mem g.inside 2) m₂,h₂,?_⟩
  have red := h₃.add (((hl.add hl).sub ((sm.add sm).add sm)).mul h₂)
  simp only [add_zero,sub_zero,zero_mul] at red
  convert red using 1
  rw [Derivation.leibniz,dh,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
    nsmul_eq_mul,smul_eq_mul]
  simp only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
  ring

theorem slope82 (co : ConstantsIn O) (g : Tangent69 h O η)
    (sm : Reduces O (η*X h) 0) (hl : Reduces O (δ η) 0)
    {x y p i E d₂ d₃ : ResidueField O}
    (np : p ≠ 0) (ii : i^2 = -1) (cp : p = -2)
    (dx : Pair74 h O η 1 x (i*p)) (dy : Pair74 h O η 1 y p)
    (he : Reduces O (η / (k h)⁻¹^2 / σ) (putConstant co (m.a:ℂ)*E))
    (h₂ : Reduces O (η^2*hor81 h 2/σ) d₂)
    (h₃ : Reduces O (η^3*hor81 h 3/σ) d₃)
    (rel : 16*d₂=i*E*p*(37*x-18*i*y)) (rel3 : d₃= -p^2*E) : E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ep := scale_pair82 h co g sm hl he
  have jet := hor_pair82 h g sm hl h₂ h₃
  have di := rootPair79 (h:=h) (η:=η) co ii
  have dp : Pair74 h O η 1 p 0 := by
    rw [cp]
    simpa only [map_neg,map_ofNat] using (Pair74.cst (h:=h) (η:=η) co (-2:ℂ))
  have dv : Pair74 h O η 1 (37*x-18*i*y) (19*i*p) := by
    have a := (dx.num 37).add (negPair74 ((di.times dy).num 18))
    simp only [Nat.cast_ofNat] at a
    convert a using 1 <;> ring
  have rhs : Pair74 h O η σ⁻¹ (i*E*p*(37*x-18*i*y)) (-19*p^2*E) := by
    convert ((di.fixed dp).times dv).times ep using 1
    · ring
    · linear_combination -19*p^2*E*ii
  have lhs := jet.num 16
  rw [Nat.cast_ofNat,rel] at lhs
  have eq := Pair74.unique79 g lhs rhs
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ResidueField O) ≠ 0) (pow_ne_zero 2 np))
  linear_combination eq - 16*rel3

end QSR.Integration.Ord.AxisField.Lower
