import Cost71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η ρ : F}
    {σ : ℕ → F} {n j m : ℕ} {s : Bool} {p : Raw}
def Bound71 (O : ValuationSubring F) (s : Bool) (x : F) :=
  ∃ a, Reduces O x a ∧ (s = true → a = 0)

theorem mono71 (st : Reduces O t 0) (sr : Reduces O ρ 0) (eq : η = t^2 * ρ)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : cost71 s n j m = true) :
    Bound71 O s (t^n * ρ^j * Pack.value σ m) := by
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  have prod : t^(a+2*b) * ρ^b * Pack.value σ m ∈ O := by
    have u : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
      apply O.prod_mem
      intro i hi
      exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at u
    rw [eq,mul_pow,← pow_mul,← mul_assoc,← pow_add] at u
    unfold a b
    rw [cost_sumx,cost_sumx]
    exact u
  simp only [cost71,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Bool.not_eq_true] at ok
  obtain ⟨⟨ha,hb⟩,hc⟩ := ok
  let u : O := ⟨_,prod⟩
  have z := ((st.pow (n-(a+2*b))).mul (sr.pow (j-b))).mul (Reduces.self u)
  dsimp only [u] at z
  rw [show t^(n-(a+2*b))*ρ^(j-b) * (t^(a+2*b) * ρ^b * Pack.value σ m) =
      (t^(n-(a+2*b))*t^(a+2*b)) * (ρ^(j-b)*ρ^b) * Pack.value σ m by ring,
      ← pow_add,← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at z
  refine ⟨_,z,fun hs => ?_⟩
  have hh := hc.resolve_left (by simp [hs])
  by_cases h : n-(a+2*b)=0
  · rw [zero_pow (by unfold a b at h; unfold b; omega : j-b ≠ 0),mul_zero,zero_mul]
  rw [zero_pow h,zero_mul,zero_mul]

theorem raw71 (st : Reduces O t 0) (sr : Reduces O ρ 0) (eq : η = t^2 * ρ)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : inside71 s n j p = true) :
    Bound71 O s (t^n * ρ^j * p.meaning σ) := by
  induction p with
  | nil =>
    change Bound71 O s (_ * 0)
    rw [mul_zero]
    exact ⟨_,Reduces.zero O,fun _ => rfl⟩
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,r,z⟩ := mono71 st sr eq slots v
    obtain ⟨b,r',z'⟩ := ih q
    have t₀ : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    exact ⟨_,(t₀.mul r).add r',fun h => by rw [z h,z' h,mul_zero,zero_add]⟩

end QSR.Integration.Ord.AxisField.Lower
