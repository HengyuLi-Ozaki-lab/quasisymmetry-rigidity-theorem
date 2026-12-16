import Rate55
import Ops55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Pack
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}

open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)


private theorem basis_rule :
    δ (basis (symbol55 h r)) = symbol55 h r 2 * symbol55 h r 17 := by
  change δ (k h * algebraMap ℂ K (m.a:ℂ)) = algebraMap ℂ K (m.a:ℂ) * δ (k h)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,mul_zero,zero_add]

private theorem dcode_ok : Good 2 dCode :=
  good_add (good_atom 2 (by decide)) (good_atom 17 (by decide)) (by decide)

private theorem dcode_val :
    value (symbol55 h r) dCode = δ (basis (symbol55 h r)) := by
  rw [basis_rule,dCode,value_add _ (good_atom 2 (by decide)) (good_atom 17 (by decide))
    (by decide),value_atom _ 2 (by decide),value_atom _ 17 (by decide)]

private theorem correct_shift (σ : ℕ → F) {p : Raw} {b : ℕ}
    (cap : p.cap (b+1)) (lt : b+3 < 65536) :
    let q := Raw.times unitCode 1 p
    q.cap (b+3) ∧ q.meaning σ = basis σ * p.meaning σ := by
  obtain ⟨ok,eq⟩ := shift σ 1 (by decide)
  rw [one_mul,pow_one] at eq
  rw [one_mul,one_mul] at ok
  obtain ⟨s,t⟩ := Raw.times_spec σ ok 1 cap (by omega)
  rw [show 2+(b+1) = b+3 by omega] at t
  exact ⟨t,by simpa [eq] using s⟩

private theorem correct_corr {a : Data} (cap : a.p.cap a.b) (lt : a.b+3 < 65536) :
    let σ := symbol55 h r
    let q := if a.d == 0 then Raw.nil else Raw.times dCode (-(a.d:ℤ)) a.p
    q.cap (a.b+3) ∧ q.meaning σ = -(a.d:K) * δ (basis σ) * a.p.meaning σ := by
  dsimp only
  split
  · next e =>
    refine ⟨trivial,?_⟩
    rw [beq_iff_eq.mp e,Nat.cast_zero,neg_zero,zero_mul,zero_mul]
    rfl
  · obtain ⟨eq,c⟩ := Raw.times_spec (symbol55 h r) dcode_ok (-(a.d:ℤ)) cap (by omega)
    refine ⟨c.mono (by omega),?_⟩
    rw [eq,dcode_val,Int.cast_neg,Int.cast_natCast]

private theorem shift_rate (x z : K) (s n : ℕ) :
    z * δ (x * (s:K) * z^n) + -(n:K) * δ z * (x * (s:K) * z^n) =
    δ x * (s:K) * z^(n+1) := by
  cases n with
  | zero => simp [Derivation.leibniz,Derivation.map_natCast,smul_eq_mul]; ring
  | succ n =>
    rw [pow_succ z (n+1),Derivation.leibniz,Derivation.leibniz_pow,
      Derivation.leibniz,Derivation.map_natCast]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
    ring

theorem Correct.diff {x : K} {a : Data} (ha : Correct (symbol55 h r) x a) :
    Correct (symbol55 h r) (δ x) a.diff := by
  intro test
  simp only [Data.diff,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨ok,lt⟩,cl⟩ := test
  obtain ⟨s,cap,eq⟩ := ha ok
  have low : a.b+1 < 65536 := by omega
  have cc := Raw.collect_cap cap low active55 (by intro i hi; exact hi)
  obtain ⟨p,sp⟩ := correct_shift (symbol55 h r) cc lt
  obtain ⟨q,sq⟩ := correct_corr h r (a:=a) cap lt
  refine ⟨s,Raw.plus_cap p q,?_⟩
  dsimp only [Data.diff]
  rw [Raw.plus_spec,sp,sq,Raw.collect_spec h r cap low cl,eq,shift_rate]

end QSR.Integration.Ord.AxisField.Lower.Pack
