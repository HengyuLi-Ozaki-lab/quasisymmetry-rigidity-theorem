import Mode128
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {ρ G Z S x z : K} {t μ a b d v : ResidueField O}

/-- A single lift with a moving coefficient. Its derivative removes
the term in G/Z without ranking the valuations of 1/Z and G. -/
theorem clock128 (co : ConstantsIn O)
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (ng : G ≠ 0) (nz : Z ≠ 0) (cl : ρ*δ Z=Z) (iz : Reduces O (1/Z) 0)
    (mg : G ∈ intrinsic h) (mz : Z ∈ intrinsic h) (ms : S ∈ intrinsic h)
    (rg : Reduces O G 0) (dg : Reduces O ((ρ*δ G-G)/G^2) v)
    (dg₁ : Reduces O (ρ*δ G/G) 1)
    (p : Flow124 h O ρ G x t a) (q : Flow124 h O ρ G z (1/μ) b)
    (exp : Expansion128 h O ρ G Z S t μ) :
    Reduces O (ρ*δ S/G^2) (expected126 t μ) := by
  obtain ⟨d₀,m₀,io,bo,eq⟩ := exp
  obtain ⟨u,r⟩ := tailFlow128 h co p q
  let l := tail128 x z
  have ns := pow_ne_zero 2 ng
  have m₁ := div_mem (mul_mem m₀ mg) mz
  have m₂ := mul_mem (pow_mem mg 2) r.mem
  have zero : Reduces O (((S-d₀*G/Z)-G^2*l)/G^2) 0 := by
    rw [sub_div,mul_div_cancel_left₀ _ ns]
    simpa only [sub_self] using eq.sub r.red
  have der := rate105 h tan nd scale (sub_mem (sub_mem ms m₁) m₂) zero
  rw [map_sub,map_sub] at der
  have small := mode128 ng nz cl iz dg io bo
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have main : Reduces O (ρ*δ (G^2*l)/G^2) (2*tail128 t (1/μ)) := by
    have a0 := (two.mul dg₁).mul r.red
    have b0 := rg.mul r.der
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow]
    simp only [show 2-1=1 by rfl,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    convert a0.add b0 using 1
    · change _ = 2*(ρ*δ G/G)*l + G*(ρ*δ l/G)
      field_simp
      ring
    · ring
  unfold expected126
  unfold tail128 at main
  convert (der.add small).add main using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

