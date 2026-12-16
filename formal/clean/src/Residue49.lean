import Assembly48

/-! Arithmetic in a valuation ring recorded with the ambient value and residue. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] {O : ValuationSubring F}
  {x y : F} {v u : ResidueField O}

theorem Reduces.zero (O : ValuationSubring F) : Reduces O 0 0 :=
  ⟨0,rfl,map_zero _⟩

theorem Reduces.one (O : ValuationSubring F) : Reduces O 1 1 :=
  ⟨1,rfl,map_one _⟩

theorem Reduces.self (a : O) : Reduces O (a:F) (residue O a) :=
  ⟨a,rfl,rfl⟩

theorem Reduces.add (p : Reduces O x v) (q : Reduces O y u) :
    Reduces O (x+y) (v+u) := by
  obtain ⟨a,rfl,rfl⟩ := p
  obtain ⟨b,rfl,rfl⟩ := q
  exact ⟨a+b,rfl,map_add _ _ _⟩

theorem Reduces.sub (p : Reduces O x v) (q : Reduces O y u) :
    Reduces O (x-y) (v-u) := by
  obtain ⟨a,rfl,rfl⟩ := p
  obtain ⟨b,rfl,rfl⟩ := q
  exact ⟨a-b,rfl,map_sub _ _ _⟩

theorem Reduces.neg (p : Reduces O x v) : Reduces O (-x) (-v) := by
  obtain ⟨a,rfl,rfl⟩ := p
  exact ⟨-a,rfl,map_neg _ _⟩

theorem Reduces.mul (p : Reduces O x v) (q : Reduces O y u) :
    Reduces O (x*y) (v*u) := by
  obtain ⟨a,rfl,rfl⟩ := p
  obtain ⟨b,rfl,rfl⟩ := q
  exact ⟨a*b,rfl,map_mul _ _ _⟩

theorem Reduces.pow (p : Reduces O x v) (n : ℕ) : Reduces O (x^n) (v^n) := by
  obtain ⟨a,rfl,rfl⟩ := p
  exact ⟨a^n,map_pow O.subtype a n,map_pow _ _ _⟩

theorem Reduces.nonzero (p : Reduces O x v) (h : v ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (p.unique (Reduces.zero O))

theorem Reduces.inv (p : Reduces O x v) (h : v ≠ 0) :
    Reduces O x⁻¹ v⁻¹ := by
  obtain ⟨a,rfl,rfl⟩ := p
  obtain ⟨b,e⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit a).mp h)
  have e₁ : (a:F)*(b:F) = 1 := congrArg Subtype.val e
  have e₂ : residue O a * residue O b = 1 := by rw [← map_mul,e,map_one]
  exact ⟨b,eq_inv_of_mul_eq_one_right e₁,eq_inv_of_mul_eq_one_right e₂⟩

theorem Reduces.div (p : Reduces O x v) (q : Reduces O y u) (h : u ≠ 0) :
    Reduces O (x/y) (v/u) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact p.mul (q.inv h)

end QSR.Integration.Ord.AxisField
