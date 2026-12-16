import Assembly98
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 7700000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
 {η : K}

/-- First two normalized jets of any nonzero intrinsic element, with the
same representative for the time scale in both derivative formulas. -/
theorem norm_rates99 {T : K} {l a b c : ResidueField O}
    (g : Tangent69 h O η) (hl : Reduces O (δ η) l)
    (mt : T ∈ intrinsic h) (nt : T ≠ 0)
    (p₁ : Reduces O (η*δ T/T) a) (p₂ : Reduces O (η^2*δ (δ T)/T) b)
    (p₃ : Reduces O (η^3*δ (δ (δ T))/T) c) :
    Pair74 h O η 1 a (b+l*a-a^2) ∧ Pair74 h O η 1 b (c+2*l*b-a*b) := by
  have m₁ := intrinsic_stable h T mt
  have m₂ := intrinsic_stable h _ m₁
  constructor
  · refine ⟨_,div_mem (mul_mem g.inside m₁) mt,by rw [one_mul]; exact p₁,?_⟩
    rw [one_mul,deriv_div δ _ _ nt,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert (p₂.add (hl.mul p₁)).sub (p₁.pow 2) using 1
    field_simp
    ring
  · refine ⟨_,div_mem (mul_mem (pow_mem g.inside 2) m₂) mt,by rw [one_mul]; exact p₂,?_⟩
    rw [one_mul,deriv_div δ _ _ nt,Derivation.leibniz,Derivation.leibniz_pow]
    have two : Reduces O 2 2 := by
      simpa only [one_add_one_eq_two] using (Reduces.one O).add (Reduces.one O)
    convert (p₃.add ((two.mul hl).mul p₂)).sub (p₁.mul p₂) using 1
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    field_simp
    ring

theorem rates99 {co : ConstantsIn O} {v b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (g : Tangent69 h O η) (sx : Reduces O (η*X h) 0)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃) :
    ∃ l : ResidueField O, Reduces O (δ η) l ∧
      Pair74 h O η 1 d (z₂+l*d-d^2) ∧ Pair74 h O η 1 u₁ (u₂+l*u₁-u₁^2) ∧
      Pair74 h O η 1 z₂ (z₃+2*l*z₂-d*z₂) ∧ Pair74 h O η 1 u₂ (u₃+2*l*u₂-u₁*u₂) ∧
      Pair74 h O η 1 γ ((l-u₁)*γ) := by
  obtain ⟨_,_,_,_,_,_,_,mZ,mJ,_,nZ,nJ,_,_,_,hz,_⟩ := chart
  obtain ⟨hj,hz₂,hj₂,hγ⟩ := pt
  have dl : δ η ∈ O := by
    have q := g.log _ g.inside
    rwa [mul_comm η, mul_div_cancel_right₀ _ g.ne] at q
  obtain ⟨l,hl⟩ : ∃ l, Reduces O (δ η) l := ⟨_,Reduces.self (⟨_,dl⟩:O)⟩
  obtain ⟨dz,dz₂⟩ := norm_rates99 h g hl mZ nZ hz hz₂ pZ
  obtain ⟨dj,dj₂⟩ := norm_rates99 h g hl mJ nJ hj hj₂ pJ
  refine ⟨l,hl,dz,dj,dz₂,dj₂,?_⟩
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [div_mul_eq_div_div,inv_pow,div_inv_eq_mul] at hγ
  refine ⟨_,div_mem (mul_mem g.inside (pow_mem mk 2)) mJ,by rw [one_mul]; exact hγ,?_⟩
  rw [one_mul,deriv_div δ _ _ nJ,Derivation.leibniz,Derivation.leibniz_pow]
  have q := ((hl.add (sx.add sx)).sub hj).mul hγ
  rw [zero_add,add_zero] at q
  convert q using 1
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,X]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower

