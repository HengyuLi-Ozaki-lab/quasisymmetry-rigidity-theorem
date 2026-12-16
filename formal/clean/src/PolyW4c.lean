import SplitW4c
import RatesW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

variable {σ : ℕ → K}

noncomputable def coefficients (A d w : K) : Subalgebra ℂ K := Algebra.adjoin ℂ {A,d,w}

theorem const_band (c : Clock O M r) (z : ℂ) :
    Band O M r E (algebraMap ℂ K z) := by
  apply Band.term 0 (M.algebraMap_mem _) (c.co _)
  rw [sh,Derivation.map_algebraMap,mul_zero,Nat.cast_zero,zero_mul,zero_add,zero_div]
  exact O.zero_mem

theorem const_strong (c : Clock O M r) (z : ℂ) :
    Strong O M r E u (algebraMap ℂ K z) := by
  apply Strong.term 0 (const_band c z)
  rw [sh,Derivation.map_algebraMap,mul_zero,Nat.cast_zero,zero_mul,zero_add,zero_div]
  simpa only [Int.cast_zero] using (Band.num (O:=O) (M:=M) (r:=r) (E:=E) 0).bound (u:=u)

theorem strong_adjoin {A d w : K} (c : Frame O M r E u)
    (a : Strong O M r E u A) (b : Strong O M r E u d) (g : Strong O M r E u w)
    (hx : x ∈ coefficients A d w) : Strong O M r E u x := by
  unfold coefficients at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact a
    · exact b
    · exact g
  | algebraMap z => exact const_strong c.toClock z
  | add _ _ _ _ a b => exact a.plus b
  | mul _ _ _ _ a b => exact a.mul b c

theorem band_rate (_c : Clock O M r) (ne : E ≠ 0) (n : ℕ)
    (mx : x ∈ M) (ox : x ∈ O) (oy : y ∈ O) (d : sh r n x = E*y) :
    Band O M r E x :=
  .term n mx ox (by rw [d,mul_div_cancel_left₀ _ ne]; exact oy)

theorem strong_rate (c : Frame O M r E u) (n : ℕ)
    (mx : x ∈ M) (ox : x ∈ O) (b : Band O M r E y) (d : sh r n x = E*y) :
    Strong O M r E u x :=
  .term n (band_rate c.toClock c.modeE.2 n mx ox b.mem.2 d)
    (by rw [d,mul_div_cancel_left₀ _ c.modeE.2];exact b.bound)

theorem low_coeff (c : Base139 O σ) :
    calm σ ∈ O ∧ drift σ ∈ O := by
  unfold calm drift
  constructor <;>
    repeat' first | exact c.mem _ | exact O.one_mem | exact natCast_mem O.toSubring 2 | exact natCast_mem O.toSubring 4 | apply O.add_mem | apply O.mul_mem | apply O.neg_mem | apply O.pow_mem

theorem slow_rates (q : Frame O M r (base σ) u)
    (c : Base139 O σ) (eq : Rates σ r) (mi : ∀ j, σ j ∈ M)
    (i₀ : Band O M r (base σ) (σ 0)) (a₀ : Band O M r (base σ) (σ 2))
    (b₀ : Band O M r (base σ) (σ 3)) :
    Strong O M r (base σ) u (σ 9) ∧ Strong O M r (base σ) u (σ 10) ∧
    Strong O M r (base σ) u (σ 11) := by
  obtain ⟨cc,dd⟩ := low_coeff c
  have a : sh r 0 (σ 9) = base σ*((-1)*σ 9*calm σ) := by
    rw [sh,Nat.cast_zero,zero_mul,add_zero,eq.a]
  have d : sh r 1 (σ 10) = base σ*(σ 10*calm σ) := by
    rw [sh,Nat.cast_one,one_mul,eq.d]
  have w : sh r 0 (σ 11) = base σ*drift σ := by
    rw [sh,Nat.cast_zero,zero_mul,add_zero,eq.w]
  have ba := band_rate q.toClock q.modeE.2 0 (mi 9) (c.mem 9)
    (O.mul_mem _ _ (O.mul_mem _ _ (O.neg_mem _ O.one_mem) (c.mem 9)) cc) a
  have bd := band_rate q.toClock q.modeE.2 1 (mi 10) (c.mem 10)
    (O.mul_mem _ _ (c.mem 10) cc) d
  have bw := band_rate q.toClock q.modeE.2 0 (mi 11) (c.mem 11) dd w
  have atom (v : K) (mv : v ∈ M) (ov : v ∈ O) :
      Band O M r (base σ) (σ 13*v) := by
    apply Band.tiny q.toClock q.oe q.modeE.2 (mul_mem (mi 13) mv)
    have ig := c.gv.inv (neg_ne_zero.mpr one_ne_zero)
    rw [base,mul_div_mul_left _ _ c.nz,div_eq_mul_inv,←inv_pow]
    exact O.mul_mem _ _ ov (O.pow_mem (as_member ig) 2)
  have r1 : Band O M r (base σ) (-1) := by
    simpa only [Int.cast_neg,Int.cast_one] using (Band.num (O:=O) (M:=M) (r:=r) (E:=base σ) (-1))
  have r2 : Band O M r (base σ) (-2) := by
    simpa only [Int.cast_neg,Int.cast_ofNat] using (Band.num (O:=O) (M:=M) (r:=r) (E:=base σ) (-2))
  have p2 : Band O M r (base σ) 2 := by
    simpa only [Int.cast_ofNat] using (Band.num (O:=O) (M:=M) (r:=r) (E:=base σ) 2)
  have p4 : Band O M r (base σ) 4 := by
    simpa only [Int.cast_ofNat] using (Band.num (O:=O) (M:=M) (r:=r) (E:=base σ) 4)
  have bc : Band O M r (base σ) (calm σ) := by
    unfold calm
    refine (Band.one.plus ((((p4.mul ba).mul a₀).mul bd).mul bw)).plus (atom _ ?_ ?_)
    · repeat' first | apply mul_mem | apply pow_mem | exact mi _
    · repeat' first | apply O.mul_mem | apply O.pow_mem | exact c.mem _
  have dr : Band O M r (base σ) (drift σ) := by
    unfold drift
    refine Band.plus ?_ (atom _ ?_ ?_)
    · repeat' first | exact ba | exact bd | exact bw | exact i₀ | exact a₀ | exact b₀ | exact r1 | exact r2 | exact p2 | apply Band.plus | apply Band.mul | apply Band.pow
    · repeat' first | apply mul_mem | apply pow_mem | exact mi _
    · repeat' first | apply O.mul_mem | apply O.pow_mem | exact c.mem _
  exact ⟨strong_rate q 0 (mi _) (c.mem _) ((r1.mul ba).mul bc) a,
    strong_rate q 1 (mi _) (c.mem _) (bd.mul bc) d,
    strong_rate q 0 (mi _) (c.mem _) dr w⟩

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

