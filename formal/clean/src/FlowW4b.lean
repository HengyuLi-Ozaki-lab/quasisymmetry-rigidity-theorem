import ModelsW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {ρ x y : K}

noncomputable def pulseW4b (σ : ℕ → K) : K :=
  σ 9*(σ 2*σ 10)^2*(σ 13)^2*(σ 1)^3 + 4*σ 9*σ 2*σ 10*σ 11*σ 13*(σ 1)^2

noncomputable def flowGW4b (σ : ℕ → K) (x v : K) : K :=
  σ 1*(1+σ 1+2*σ 13*(σ 1)^2+pulseW4b σ) - (σ 1)^2*(x+v)

noncomputable def flowZW4b (σ : ℕ → K) (x v : K) : K :=
  σ 13*(-σ 1-2*σ 13*(σ 1)^2-2*pulseW4b σ+σ 1*(2*x+v))

theorem flowG_specW4b (σ : ℕ → K) :
    (drive131 1).eval σ = flowGW4b σ (coreX140.eval σ) (coreV140.eval σ) := by
  simp only [drive131,if_true,Form65.eval,coreX140,coreV140,flowGW4b,pulseW4b]
  push_cast
  ring

theorem flowZ_specW4b (σ : ℕ → K) :
    (drive131 13).eval σ = flowZW4b σ (coreX140.eval σ) (coreV140.eval σ) := by
  norm_num [drive131,Form65.eval,coreX140,coreV140,flowZW4b,pulseW4b]
  ring

theorem flow_specW4b (c : Base139 O σ)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (ex : Tiny134 O (σ 9*σ 9) (coreX140.eval σ - x))
    (ev : Tiny134 O (σ 9*σ 9) (coreV140.eval σ - y)) :
    Tiny134 O (σ 9*σ 9) (ρ*δ (σ 1) - flowGW4b σ x y) ∧
    Tiny134 O (monW4a.eval σ) (ρ*δ (σ 13) - flowZW4b σ x y) := by
  constructor
  · rw [law 1 (by decide),flowG_specW4b]
    convert (ex.add ev).mul (O.neg_mem _ (O.pow_mem (c.mem 1) 2)) using 1
    unfold flowGW4b
    ring
  · rw [law 13 (by decide),flowZ_specW4b]
    have e := ((ex.add ex).add ev).mul (c.mem 1)
    have ee : Tiny134 O (monW4a.eval σ)
        (σ 13*(σ 1*((coreX140.eval σ - x + (coreX140.eval σ - x)) +
          (coreV140.eval σ - y)))) := by
      unfold Tiny134
      rw [monW4a_eval,pow_two,mul_comm _ (σ 13),mul_div_mul_left _ _ c.nz]
      exact e
    convert ee using 1
    unfold flowZW4b
    ring

noncomputable def AllRatesW4b (O : ValuationSubring K) (ρ s x : K) : Prop :=
  ∀ n : ℕ, Tiny134 O s ((fun y => ρ*δ y)^[n] x)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem allRatesW4b {η s : K} {d : ResidueField O}
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mr : ρ ∈ intrinsic h) (mx : x ∈ intrinsic h) (e : Tiny134 O s x) :
    AllRatesW4b O ρ s x := by
  intro n
  induction n generalizing x with
  | zero => exact e
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (mul_mem mr (intrinsic_stable h _ mx)) (e.rate tan nd scale mx)

end QSR.Integration.Ord.AxisField.Lower
