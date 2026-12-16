import Dot85
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def flag85 (l j i : ℕ) : ℕ := if tiny84 l j i then 1 else 0

noncomputable def cost85 (l j D n m : ℕ) : Bool :=
  let a := dot85 wt77 m
  let b := dot85 tag84 m
  let c := dot85 speed77 m
  let z := dot85 (band84 l) m
  Nat.ble c j && Nat.ble (a+2*c) (n+2*j) && Nat.ble (b+c) (2+j) && Nat.ble z D &&
    Nat.ble (dot85 (band84 (l+2)) m) 0 && (Nat.ble (a+2*c+1) (n+2*j) || Nat.ble (b+c+1) (2+j) ||
      Nat.ble (z+1) D || Nat.ble 1 (dot85 (flag85 l j) m))

noncomputable def inside85 (l j D n : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost85 l j D n m && r)
noncomputable def check85 (l j D : ℕ) (p : Pack.Data) : Bool :=
  p.ok && Nat.ble (36*6*p.b+1) 65536 && inside85 l j D (4+p.d) p.p

theorem cap_wt85 : ∀ i, i<36 → wt77 i ≤ 6 := by
  intro i hi;interval_cases i <;> decide

theorem cap_speed85 : ∀ i, i<36 → speed77 i ≤ 6 := by
  intro i hi;interval_cases i <;> decide

theorem safe_eq85 (l m : ℕ) :
    Nat.ble (cost63 (band84 (l+2)) m 36) 0 = safe84 l m := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq,nonpos_iff_eq_zero,cost_sumx,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _),Finset.mem_range,safe84,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,band84]
  apply forall_congr'
  intro i; apply forall_congr';intro hi
  split_ifs with h
  · simp [show ¬speed77 i ≤ l+1 by omega]
  · simp [show speed77 i ≤ l+1 by omega]

theorem marked_eq85 (l j m : ℕ) :
    Nat.ble 1 (cost63 (flag85 l j) m 36) = marked84 l j m := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq,marked84,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  rw [show 1 ≤ cost63 (flag85 l j) m 36 ↔ ¬cost63 (flag85 l j) m 36 = 0 by omega]
  simp only [cost_sumx,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),Finset.mem_range]
  push_neg
  apply exists_congr
  intro i
  apply and_congr_right;intro hi
  by_cases p : tiny84 l j i = true <;> simp [flag85,p]
  omega

theorem fast_cost85 {m b : ℕ} (h : Good b m) (lim : 36*6*b < 65536)
    (l j D n : ℕ) : cost85 l j D n m = cost84 l j D n m := by
  have t : ∀ i, i<36 → tag84 i ≤ 6 := by intro i _;unfold tag84;split <;> decide
  have d (l) : ∀ i, i<36 → band84 l i ≤ 6 := by intro i _;unfold band84;split <;> decide
  have f : ∀ i, i<36 → flag85 l j i ≤ 6 := by intro i _;unfold flag85;split <;> decide
  unfold cost85 cost84
  rw [dot_eq85 h lim cap_wt85,dot_eq85 h lim t,dot_eq85 h lim cap_speed85,
    dot_eq85 h lim (d l),dot_eq85 h lim (d (l+2)),dot_eq85 h lim f,safe_eq85,marked_eq85]

theorem fast_raw85 {b : ℕ} {p : Raw} (h : p.cap b) (lim : 36*6*b < 65536)
    (l j D n : ℕ) : inside85 l j D n p = inside84 l j D n p := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change (cost85 l j D n i && inside85 l j D n p) = (cost84 l j D n i && inside84 l j D n p)
    rw [ih h.2,fast_cost85 h.1 lim]


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

include h r in
theorem checked85 (term : Term55) (q : check85 l j D (runCode term) = true) :
    check84 l j D (runCode term) = true := by
  simp only [check85,Bool.and_eq_true,Nat.ble_eq] at q
  obtain ⟨⟨ok,b⟩,c⟩ := q
  have lim : 36*6*(runCode term).b < 65536 := b
  have cap := (runCode_spec h r term ok).2.1
  rw [fast_raw85 cap lim] at c
  exact Bool.and_eq_true_iff.mpr ⟨ok,c⟩

end QSR.Integration.Ord.AxisField.Lower
