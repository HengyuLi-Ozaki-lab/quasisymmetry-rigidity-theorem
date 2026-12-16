import QSR.Target
open Set Matrix
open scoped ContDiff
namespace Fresh
noncomputable section
abbrev E := Fin 3 → ℝ
abbrev F := E → E
abbrev S := E → ℝ
def smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Set E) (f : E → Y) :=
  ∃ U, IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ f U
def bd (D : Set E) (x : E) (r : S) :=
  r x = 0 ∧ fderiv ℝ r x ≠ 0 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ r U ∧
    ∀ y ∈ U, (y ∈ D ↔ r y < 0)
def torus : Set E := {x | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 2)^2 + x 2 ^ 2 ≤ 1}
def domain (D : Set E) :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
  (∀ x ∈ frontier D, ∃ r, bd D x r) ∧
  ∃ f g : F, smooth torus f ∧ smooth (closure D) g ∧
    (∀ ⦃x⦄, x ∈ torus → f x ∈ closure D) ∧ (∀ ⦃y⦄, y ∈ closure D → g y ∈ torus) ∧
    (∀ ⦃x⦄, x ∈ torus → g (f x) = x) ∧ (∀ ⦃y⦄, y ∈ closure D → f (g y) = y)
def dot (a b : E) : ℝ := ∑ i, a i * b i
def cp (a b : E) : E :=
  ![a 1*b 2 - a 2*b 1, a 2*b 0 - a 0*b 2, a 0*b 1 - a 1*b 0]
def G (p : S) (x : E) : E := fun i => fderiv ℝ p x (Pi.single i 1)
def d (B : F) (x : E) (i : Fin 3) : E := fderiv ℝ B x (Pi.single i 1)
def div (B : F) (x : E) : ℝ := ∑ i, d B x i i
def J (B : F) (x : E) : E :=
  ![d B x 1 2 - d B x 2 1, d B x 2 0 - d B x 0 2, d B x 0 1 - d B x 1 0]
def eq (D : Set E) (B : F) (p : S) :=
  smooth (closure D) B ∧ smooth (closure D) p ∧ (∀ x ∈ D, div B x = 0) ∧
  (∀ x ∈ D, cp (J B x) (B x) = G p x) ∧
  (∀ x ∈ frontier D, ∀ r, bd D x r → fderiv ℝ r x (B x) = 0) ∧
  (∀ x ∈ closure D, B x ≠ 0)
def flux (D : Set E) (B : F) (p ψ : S) :=
  smooth (closure D) ψ ∧ (∀ x ∈ D, dot (B x) (G ψ x) = 0) ∧
  (∃ c : ℝ, ∀ x ∈ frontier D, ψ x = c) ∧
  (∃ γ : ℝ → E, (ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
     (∀ s t, γ s = γ t ↔ ∃ n : ℤ, s = t + n * (2 * Real.pi))) ∧ range γ ⊆ D ∧
    (∀ x ∈ closure D, G ψ x = 0 ↔ x ∈ range γ) ∧
    ∀ t, (∀ v : E, v ≠ 0 → dot (deriv γ t) v = 0 →
                   0 < dot (fderiv ℝ (G ψ) (γ t) v) v) ∨
         (∀ v : E, v ≠ 0 → dot (deriv γ t) v = 0 →
                   dot (fderiv ℝ (G ψ) (γ t) v) v < 0)) ∧
  (∃ P : ℝ → ℝ, ∀ x ∈ closure D, p x = P (ψ x))
def qs (D : Set E) (B : F) (p ψ : S) (u : F) :=
  flux D B p ψ ∧ smooth (closure D) u ∧ (∃ x ∈ closure D, u x ≠ 0) ∧
  (∀ x ∈ D, div u x = 0) ∧ (∀ x ∈ D, cp (B x) (u x) = G ψ x) ∧
  (∀ x ∈ D, cp (J B x) (u x) + G (fun y => dot (u y) (B y)) x = 0)
def killing (D : Set E) (u : F) :=
  ∀ x ∈ closure D, ∀ i j : Fin 3, d u x i j + d u x j i = 0
theorem dom (D : Set E) : QSR.Target.Domain D ↔ domain D := by
  constructor <;> rintro ⟨a,b,c,e,f⟩ <;> exact ⟨a,b,c,e,f⟩
theorem mhd (D : Set E) (B : F) (p : S) : QSR.Target.Equilibrium D B p ↔ eq D B p := by
  constructor <;> rintro ⟨a,b,c,e,f,g⟩ <;> exact ⟨a,b,c,e,f,g⟩
theorem strong (D : Set E) (B : F) (p ψ : S) (u : F) :
    QSR.Target.StrongQS D B p ψ u ↔ qs D B p ψ u := by
  constructor <;> rintro ⟨⟨a,b,c,e,f⟩,g,h,i,j,k⟩ <;> exact ⟨⟨a,b,c,e,f⟩,g,h,i,j,k⟩
theorem kill (D : Set E) (u : F) : QSR.Target.Killing D u ↔ killing D u := by
  constructor
  · intro k x hx i j
    have h : (d u x i j + d u x j i) / 2 = (0:ℝ) := congrFun (congrFun (k x hx) i) j
    exact (div_eq_zero_iff.mp h).resolve_right two_ne_zero
  · intro k x hx
    funext i j
    change (d u x i j + d u x j i) / 2 = 0
    rw [k x hx i j, zero_div]
theorem agree : QSR.Target.ConjectureA ↔
    ∀ D B p, domain D → eq D B p → (∃ ψ u, qs D B p ψ u) →
      ∃ χ U, qs D B p χ U ∧ killing D U := by
  simp only [QSR.Target.ConjectureA, dom, mhd, strong, kill]
#print axioms Fresh.agree
end
end Fresh
