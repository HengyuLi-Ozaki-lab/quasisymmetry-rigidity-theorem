import ScatterBG
import StepsBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
noncomputable def goodBG : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun i => decide ((i < 15 ∨ 22 ≤ i ∧ i ≤ 29)))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem diff_specBG {σ : ℕ → K} {ρ : K} {D : ℕ → Form65}
    (law : ∀ i : ℕ, (i < 15 ∨ 22 ≤ i ∧ i ≤ 29) → ρ*δ (σ i) = (D i).eval σ)
    (p : Form65) (ok : goodBG p = true) :
    ρ*δ (p.eval σ) = (diff131 D p).eval σ := by
  induction p with
  | lit z =>
    change ρ*δ (z:K) = ((0:ℤ):K)
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero]
  | atom i =>
    change decide ((i < 15 ∨ 22 ≤ i ∧ i ≤ 29)) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (goodBG x && goodBG y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ + y.eval σ) =
      (diff131 D x).eval σ + (diff131 D y).eval σ
    rw [map_add,mul_add,hx ox,hy oy]
  | mul x y hx hy =>
    change (goodBG x && goodBG y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ * y.eval σ) =
      (diff131 D x).eval σ * y.eval σ + x.eval σ * (diff131 D y).eval σ
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,← hx ox,← hy oy]
    ring



variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K} {σ : ℕ → K}

theorem wideMem (q : ∀ j, (j<15 ∨ 22 ≤ j ∧ j ≤ 29) → σ j∈intrinsic h)
    {P : Form65} (ok : goodBG P = true) : P.eval σ∈intrinsic h := by
  induction P with
  | lit z => exact intCast_mem (intrinsic h) z
  | atom i => exact q i (of_decide_eq_true ok)
  | add x y hx hy =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact add_mem (hx u) (hy v)
  | mul x y hx hy =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact mul_mem (hx u) (hy v)


structure MotionBG (h : Ready u m) (O : ValuationSubring K) (η : K) (σ : ℕ → K) : Prop where
  base : DeepMotion h O η σ
  inside : ∀ j, j<15 ∨ 22 ≤ j ∧ j ≤ 29 → σ j∈intrinsic h
  drive : ∀ j, j<15 ∨ 22 ≤ j ∧ j ≤ 29 → η*δ (σ j)=(speed j).eval σ

theorem scatterMotionBG {r : Remaining} {s : ℂ}
    (q : DeepMotion h O η (liftJet h s (FourthAT.scatter h r σ))) :
    MotionBG h O η (liftJet h s (FourthAT.scatter h r σ)) := by
  let τ := liftJet h s (FourthAT.scatter h r σ)
  have hc (j : ℕ) (hj : 22 ≤ j ∧ j ≤ 29) :
      ∃ z : ℂ, τ j=algebraMap ℂ K z ∧ speed j=.lit 0 := by
    obtain ⟨l,u⟩ := hj
    interval_cases j
    · exact ⟨(r.m₂ 0:ℂ),rfl,rfl⟩
    · exact ⟨(r.m₂ 1:ℂ),rfl,rfl⟩
    · exact ⟨(r.m₂ 2:ℂ),rfl,rfl⟩
    · exact ⟨(r.f₃ 0:ℂ),rfl,rfl⟩
    · exact ⟨(r.f₃ 1:ℂ),rfl,rfl⟩
    · exact ⟨(r.f₃ 2:ℂ),rfl,rfl⟩
    · exact ⟨(r.f₃ 3:ℂ),rfl,rfl⟩
    · exact ⟨(r.n₂:ℂ),rfl,rfl⟩

  change MotionBG h O η τ
  refine ⟨q,?_,?_⟩
  · rintro j (h₀|h₁)
    · exact q.old.inside j h₀
    · obtain ⟨z,e,_⟩ := hc j h₁
      rw [e];exact (intrinsic h).algebraMap_mem _
  · rintro j (h₀|h₁)
    · exact q.drive j h₀
    · obtain ⟨z,e,d⟩ := hc j h₁
      rw [e,d,lit_evalHW1j,Int.cast_zero,δ.map_algebraMap,mul_zero]
theorem derivativeBG {p : Form65} {z : K}
    (l : MotionBG h O η σ) (g : Tangent69 h O η)
    (ok : goodBG p=true) (x : Tiny134 O z (p.eval σ)) :
    Tiny134 O z ((D6 p).eval σ) := by
  have d := x.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (wideMem l.inside ok)
  rw [diff_specBG l.drive _ ok] at d
  exact d

theorem shiftBG {p : Form65} {z : K}
    (l : MotionBG h O η σ) (g : Tangent69 h O η)
    (ok : goodBG p=true) (x : Tiny134 O z (p.eval σ)) (n : ℤ) :
    Tiny134 O z ((subHW1j (D6 p) (.mul (.lit n) p)).eval σ) := by
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j]
  exact (derivativeBG l g ok x).sub (x.num n)


end QSR.Integration.Ord.AxisField.Lower.OriginAS
