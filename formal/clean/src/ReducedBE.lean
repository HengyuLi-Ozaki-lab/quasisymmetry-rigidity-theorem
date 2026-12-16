import GainBE
import LastCBE
import LastKBE
import DefectsBE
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

structure Reduced (O : ValuationSubring K) (σ : ℕ → K) (ρ R S : K) : Prop where
  rg : Tiny134 O (ρ^9*(R^2*S)) (g.eval σ)
  rb : Tiny134 O (ρ^9*(R^2*S)) (b.eval σ)
  rc : Tiny134 O (ρ^10*(R^2*S)) (leadC.eval σ)
  rk : Tiny134 O (ρ^10*(R^2*S)) (leadK.eval σ)

theorem toReduced (v : Bound O σ ρ R S)
    (r : Output O σ (ρ^9*(R^2*S))) : Reduced O σ ρ R S := by
  have gc := posTiny v.at₀ factorCg (by decide +kernel) r.hg
  have bc := posTiny v.at₀ factorCb (by decide +kernel) r.hb
  have gk := posTiny v.at₀ factorKg (by decide +kernel) r.hg
  have bk := posTiny v.at₀ factorKb (by decide +kernel) r.hb
  have cc := posTiny v.at₀ facc (by decide +kernel) r.hc
  have ff := posTiny v.at₀ facf (by decide +kernel) r.hf
  have kc := posTiny v.at₀ (.mul (.lit 10) facc) (by decide +kernel) r.hc
  have ce := v.sound lastC
  have ke := v.sound lastK
  change Tiny134 O _ ((subHW1j (subHW1j (subHW1j (.mul facc c)
    (.mul factorCg g)) (.mul factorCb b)) leadC).eval σ) at ce
  change Tiny134 O _ ((subHW1j (subHW1j (subHW1j (.add (.mul facf f)
    (.mul (.mul (.lit 10) facc) c)) (.mul factorKg g)) (.mul factorKb b)) leadK).eval σ) at ke
  simp only [subHW1j_eval,add_evalHW1j,mul_evalHW1j] at ce ke kc
  exact ⟨r.hg,r.hb,((cc.sub gc).sub bc).right140 ce,(((ff.add kc).sub gk).sub bk).right140 ke⟩

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
