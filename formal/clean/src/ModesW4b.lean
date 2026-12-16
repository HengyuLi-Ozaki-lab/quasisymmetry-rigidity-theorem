import AssemblyW4b
import FilterW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

noncomputable def ModesW4b (O : ValuationSubring K) (i : ℂ) : Prop :=
  let A := (k h)⁻¹^2
  let Z := big95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let Y := 1/(A*Z)
  ∀ (p q l : ℕ) (x : K), x ∈ intrinsic h → x ∈ O → Reduces O (ρ*δ x) 0 →
    ∀ (lit : List ℤ),
      let s := E^p*A^q*Y^l
      let n := (p:ℤ)-l
      ModeW4b O ρ n s ∧
      Tiny134 O s (shiftListW4b ρ lit (s*x) - (weightW4b n lit:K)*(s*x))

theorem modesW4b {co : ConstantsIn O} {v b d u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (v1 : z₂/d^2=1) (tan : Tangent69 h O η) :
    ModesW4b h O i := by
  unfold ModesW4b
  intro A Z ρ E Y p q l x mx ox dx lit s n
  let V := ρ^2*δ^[2] Z/Z
  obtain ⟨_,_,_,_,nd,_,_,mZ,_,_,nZ,_,_,_,_,rate,_⟩ := id chart
  obtain ⟨scale,_,rv,_,_,rc⟩ := lifts102 h r chart pt
  rw [v1] at rv
  obtain ⟨mr,me,_⟩ := memory102 h r chart
  obtain ⟨_,_,ne,se,_⟩ := id drive
  have ma : A ∈ intrinsic h :=
    pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 2
  have my : Y ∈ intrinsic h := div_mem (one_mem _) (mul_mem ma mZ)
  have ms : s ∈ intrinsic h := mul_mem (mul_mem (pow_mem me p) (pow_mem ma q)) (pow_mem my l)
  have nz := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have clock : ρ*δ Z = Z := div_mul_cancel₀ _ nz
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have dA : δ A = -2*X h*A := by
    unfold A X
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
    ring
  have ra : ModeW4b O ρ 0 A := by
    refine ⟨?_,nA⟩
    have kx := (rc.mul se).neg
    rw [div_mul_cancel₀ _ ne,mul_zero,neg_zero] at kx
    rw [dA,← mul_assoc ρ _ A, mul_div_cancel_right₀ _ nA,Int.cast_zero]
    convert kx using 1
    ring
  have rz : ModeW4b O ρ 1 Z := by
    refine ⟨?_,nZ⟩
    rw [clock,div_self nZ,Int.cast_one]
    exact Reduces.one _
  have re : ModeW4b O ρ 1 E := by
    refine ⟨?_,ne⟩
    have de : ρ*δ E=(1-(V-1))*E := (rates102 h r chart).1
    rw [de,mul_div_cancel_right₀ _ ne,Int.cast_one]
    simpa only [sub_self,sub_zero] using (Reduces.one O).sub (rv.sub (Reduces.one O))
  have mode : ModeW4b O ρ n s := by
    have e := ((re.pow p).mul (ra.pow q)).mul ((ra.mul rz).inv.pow l)
    simp only [mul_one,mul_zero,zero_add,add_zero,mul_neg,← sub_eq_add_neg] at e
    exact e
  exact ⟨mode,filterW4b co tan nd scale mr ms mode mx ox dx lit⟩

end QSR.Integration.Ord.AxisField.Lower
