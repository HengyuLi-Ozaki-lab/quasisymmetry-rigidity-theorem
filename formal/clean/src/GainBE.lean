import SoundBE
import JudgeBE
import RelativeBE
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

noncomputable def positive : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true
    (fun i _ _ r => decide (1 ≤ cost i) && r)

theorem posRaw (c : At O σ ρ) (p : Raw) (h : positive p=true) :
    p.meaning σ/ρ∈O := by
  induction p with
  | nil => change (0:K)/_∈O;rw [zero_div];exact O.zero_mem
  | node i u p ih =>
    change (decide (1≤cost i) && positive p)=true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (of_decide_eq_true a)
    have z := c.mono i
    rw [hd,pow_add,pow_one,←div_div] at z
    have w := O.toSubring.mul_mem z (O.pow_mem (as_member c.sr) d)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ c.nr)] at w
    rw [Raw.mn,add_div,mul_div_assoc]
    exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem O.toSubring u) w) (ih b)

theorem posTiny (c : At O σ ρ) (j : Form65)
    (h : (j.code.ok && positive j.code.p)=true) {x : K}
    (r : Tiny134 O (ρ^9*T) x) : Tiny134 O (ρ^10*T) (j.eval σ*x) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have v := r.mul (posRaw c _ b)
  unfold Tiny134 at v
  rw [form_code131 _ _ a,div_mul_eq_mul_div,div_div,←mul_assoc,←pow_succ'] at v
  exact v

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
