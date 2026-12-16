import Residue49

/-! A single valuation for all finite scales. The ultrafilter is applied
to membership in subrings of the same field. No limits of derivations or
of residues in different fields are taken. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast

open Filter IsLocalRing
variable {F : Type} [Field F]
set_option maxHeartbeats 900000

noncomputable def limitPlace (U : Ultrafilter ℕ) (W : ℕ → ValuationSubring F) :
    ValuationSubring F where
  carrier := {x | ∀ᶠ n in (U : Filter ℕ), x ∈ W n}
  zero_mem' := Eventually.of_forall fun n => (W n).zero_mem
  one_mem' := Eventually.of_forall fun n => (W n).one_mem
  add_mem' := fun hx hy => (hx.and hy).mono fun n h => (W n).add_mem _ _ h.1 h.2
  neg_mem' := fun hx => hx.mono fun n h => (W n).neg_mem _ h
  mul_mem' := fun hx hy => (hx.and hy).mono fun n h => (W n).mul_mem _ _ h.1 h.2
  mem_or_inv_mem' := fun x => Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun n => (W n).mem_or_inv_mem x)

theorem limitPlace_reduces (U : Ultrafilter ℕ) (W : ℕ → ValuationSubring F) {x : F}
    (small : ∀ᶠ n in (U : Filter ℕ), Reduces (W n) x 0) :
    Reduces (limitPlace U W) x 0 := by
  let O := limitPlace U W
  have mem : x ∈ O := by
    change ∀ᶠ n in (U : Filter ℕ), x ∈ W n
    filter_upwards [small] with n h
    obtain ⟨a,rfl,_⟩ := h
    exact a.property
  let p : O := ⟨x,mem⟩
  refine ⟨p,rfl,?_⟩
  by_contra nz
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit p).mp nz)
  have eq : x*(y:F) = 1 := congrArg Subtype.val e
  have ey : ∀ᶠ n in (U : Filter ℕ), (y:F) ∈ W n := y.property
  obtain ⟨n,h,g⟩ := (small.and ey).exists
  have hx := h.mul (Reduces.self (⟨y,g⟩ : W n))
  change Reduces (W n) (x*(y:F)) _ at hx
  rw [eq,zero_mul] at hx
  exact zero_ne_one (hx.unique (Reduces.one _))

theorem limitPlace_order (U : Ultrafilter ℕ) (hi : (U : Filter ℕ) ≤ atTop)
    (W : ℕ → ValuationSubring F) {x ε : F} (ne : ε ≠ 0)
    (small : ∀ n, Reduces (W n) ε 0)
    (order : ∀ n, Reduces (W n) (x / ε^n) 0) (m : ℕ) :
    Reduces (limitPlace U W) (x / ε^m) 0 := by
  apply limitPlace_reduces
  filter_upwards [(eventually_ge_atTop m).filter_mono hi] with n hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have r := (order (m+k)).mul ((small (m+k)).pow k)
  have id : x / ε^(m+k) * ε^k = x / ε^m := by
    rw [pow_add]
    field_simp
    ring
  rwa [id,zero_mul] at r

end QSR.Integration.Ord.AxisField.Fast
