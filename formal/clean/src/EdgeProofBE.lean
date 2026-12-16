import EdgeBE
import ReducedBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

structure BoundsFront (O : ValuationSubring K) (σ : ℕ → K) (ρ R S : K) : Prop where
  rg : Tiny134 O (ρ^2*R) (frontG.eval σ)
  rb : Tiny134 O (ρ^4*R) (frontB.eval σ)
  rc : Tiny134 O (ρ^8*(R*S)) (frontC.eval σ)
  rk : Tiny134 O (ρ^10*(R^2*S)) (frontK.eval σ)

theorem weaken {x y z : K} (h : Tiny134 O y x) (ny : y≠0) (b : y/z∈O) :
    Tiny134 O z x := by
  unfold Tiny134 at *
  have r := smulW1f h b
  rwa [div_mul_div_cancel₀ ny] at r

theorem shrink {x : K} (v : Bound O σ ρ R S) (sr : S∈O) (j k : ℕ) (le : k ≤ j)
    (h : Tiny134 O (ρ^j*(R^2*S)) x) : Tiny134 O (ρ^k*R) x := by
  refine weaken h (mul_ne_zero (pow_ne_zero _ v.at₀.nr) (mul_ne_zero (pow_ne_zero _ v.nr) v.ns)) ?_
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ v.at₀.nr)]
  convert O.toSubring.mul_mem (O.pow_mem (as_member v.at₀.sr) m) (O.toSubring.mul_mem v.rr sr) using 1
  rw [div_eq_iff v.nr];ring

theorem toBounds (v : Bound O σ ρ R S) (sr : Reduces O R 0) (sm : S∈O) (me : ∀ j, σ j∈O)
    (e : Reduced O σ ρ R S) : BoundsFront O σ ρ R S := by
  have hg := v.near sr (by decide) checkFrontG
  have hb := v.near sr (by decide) checkFrontB
  have hc := v.near sr (by decide) checkFrontC
  have hk := v.near sr (by decide) checkFrontK
  rw [tailG,subHW1j_eval,pow_one,pow_zero,mul_one] at hg
  rw [tailB,subHW1j_eval,pow_one,pow_zero,mul_one] at hb
  rw [tailC,subHW1j_eval,pow_one,pow_one] at hc
  rw [tailK,subHW1j_eval,subHW1j_eval,subHW1j_eval,mul_evalHW1j,
    mul_evalHW1j,mul_evalHW1j,pow_one] at hk
  refine ⟨(shrink v sm 9 2 (by decide) e.rg).right140 hg,
    (shrink v sm 9 4 (by decide) e.rb).right140 hb,?_,?_⟩
  · have nr := v.nr
    have np := v.at₀.nr
    have ns := v.ns
    refine Tiny134.right140 (weaken e.rc
      (mul_ne_zero (pow_ne_zero _ np) (mul_ne_zero (pow_ne_zero _ nr) ns)) ?_) hc
    convert O.toSubring.mul_mem (O.pow_mem (as_member v.at₀.sr) 2) v.rr using 1
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ np) (mul_ne_zero nr ns))];ring
  · have gm := posTiny v.at₀ mulG (by decide +kernel) e.rg
    have bm := posTiny v.at₀ mulB (by decide +kernel) e.rb
    exact (((e.rk.mul (member131 me mulK)).sub gm).sub bm).right140 hk

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
