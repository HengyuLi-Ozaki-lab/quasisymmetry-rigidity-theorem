import TransferBH
import GapBH
import LoadsBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}

noncomputable def initialBL (j k : ℕ) (m : ℤ) : Form65 :=
  .mul (.lit m) (subHW1j (.atom j) (.mul (.lit 4) (.atom k)))

theorem testMBL : check dblBB 9 0 2 (subHW1j gapM (initialBL 16 12 1))=true := by decide +kernel
theorem testDBL : check dblBB 9 0 2 (subHW1j gapD (initialBL 17 16 1))=true := by decide +kernel
theorem testQBL : check dblBB 9 0 2 (subHW1j gapQ (initialBL 15 11 4))=true := by decide +kernel

theorem Source.propagate (s : Source O ρ θ σ τ) {j k : ℕ} {m : ℤ} {p : Form65}
    (ok : check dblBB 9 0 2 (subHW1j p (initialBL j k m))=true)
    (nm : m≠0)
    (raw : Matched O θ (ρ^9) (p.eval σ) (p.eval τ))
    (u : Tiny134 O θ ((σ k-τ k)/ρ^2)) : Tiny134 O θ ((σ j-τ j)/ρ^2) := by
  have w := s.toCoupled
  have h := w.high ok
  rw [subHW1j_eval,subHW1j_eval] at h
  have lead := (h.push (raw.lower w.close.nr (as_member w.close.sr) (by decide))).diff
  simp only [initialBL,mul_evalHW1j,subHW1j_eval,lit_evalHW1j,atom_evalHW1j] at lead
  rw [←mul_sub] at lead
  have tiny := Tiny134.unit138 s.co _ nm lead
  have mul : Tiny134 O θ (((4:ℤ):K)*((σ k-τ k)/ρ^2)) := u.num 4
  have z : Tiny134 O θ
      ((σ j-((4:ℤ):K)*σ k-(τ j-((4:ℤ):K)*τ k))/ρ^2) := by
    unfold Tiny134
    rw [div_div,mul_comm (ρ^2) θ]
    exact tiny
  convert z.add mul using 1
  ring

theorem Source.extras (s : Source O ρ θ σ τ)
    (t : Tangent69 h O η) (l : DeepMotion h O η σ)
    (y : Tiny134 O θ ((σ 11-τ 11)/ρ^2))
    (z : Tiny134 O θ ((σ 12-τ 12)/ρ^2)) :
    ∀ j, 15 ≤ j → j ≤ 17 → Tiny134 O θ ((σ j-τ j)/ρ^2) := by
  have m := s.solveM
  have d := s.toCoupled.transM t l m
  have q := s.solveQ d m
  have v := s.propagate testMBL (by decide) m z
  intro j a b
  interval_cases j
  · exact s.propagate testQBL (by decide) q y
  · exact v
  · exact s.propagate testDBL (by decide) d v

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
