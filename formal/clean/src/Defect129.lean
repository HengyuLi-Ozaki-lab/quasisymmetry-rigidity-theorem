import Assembly128
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

noncomputable def defect129 {F : Type*} [Field F] (G Z S x z d : F) : F :=
  z*(S-d*G/Z-G^2*tail128 x z)

theorem obtain129 (co : ConstantsIn O) {ρ G Z S x z d : K} {t μ a b : ResidueField O}
    (ng : G ≠ 0) (nu : μ ≠ 0)
    (p : Flow124 h O ρ G x t a) (q : Flow124 h O ρ G z (1/μ) b)
    (md : d ∈ intrinsic h) (id₀ : d ∈ O) (rd : ρ*δ d/G ∈ O)
    (hz : Reduces O (defect129 G Z S x z d/G^2) 0) :
    Expansion128 h O ρ G Z S t μ := by
  obtain ⟨_,r⟩ := tailFlow128 h co p q
  refine ⟨d,md,id₀,rd,?_⟩
  have nz := div_ne_zero (one_ne_zero : (1 : ResidueField O) ≠ 0) nu
  have u := hz.div q.red nz
  rw [defect129,mul_div_assoc,mul_div_cancel_left₀ _ (q.red.nonzero nz),
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 ng),zero_div] at u
  simpa only [sub_add_cancel,zero_add] using u.add r.red

end QSR.Integration.Ord.AxisField.Lower
