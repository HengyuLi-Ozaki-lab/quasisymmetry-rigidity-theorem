import Face82
import Direction82
import Poly82
import Low82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

set_option maxHeartbeats 50000000
theorem top_zero82 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (ns : σ ≠ 0) (ss : Reduces O σ 0) (es : η/(k h)⁻¹^2/σ ∈ O)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i / σ^higher82 i ∈ O)
    (n j : ℕ) (c x y : Term55) (zero : read55 h r x = 0)
    (cert : check82 n j (runCode (.sub (.mul c x) (.mul (.pow (.atom 0) n) y))) = true) :
    Reduces O (η^j * read55 h r y / σ) 0 := by
  have q := low82 h r co st ns ss es slots n j _ cert
  change Reduces O ((k h)⁻¹^n*η^j*(read55 h r c*read55 h r x -
    (k h)^n*read55 h r y)/σ) 0 at q
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [zero,mul_zero,zero_sub,mul_neg,neg_div] at q
  have out := q.neg
  rw [neg_neg,neg_zero,show (k h)⁻¹^n*η^j*((k h)^n*read55 h r y) =
    ((k h)⁻¹*k h)^n*(η^j*read55 h r y) by ring,inv_mul_cancel₀ nk,one_pow,one_mul] at out
  exact out

theorem read82P0 : read55 h r top82P0 =
    poly82P0 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82P1 : read55 h r top82P1 =
    poly82P1 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82P2 : read55 h r top82P2 =
    poly82P2 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82H0 : read55 h r top82H0 =
    poly82H0 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82G0 : read55 h r top82G0 =
    poly82G0 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82G1 : read55 h r top82G1 =
    poly82G1 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem read82B0 : read55 h r top82B0 =
    poly82B0 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (k h)⁻¹
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (Delta82 h)
      (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) ((k h)^2) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

end QSR.Integration.Ord.AxisField.Lower
