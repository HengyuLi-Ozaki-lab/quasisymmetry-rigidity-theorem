import Bridge28

/-! Constant arrays, including the order-four inverse used in completeLower. -/
noncomputable section
namespace QSR.Integration.Transport.Bridge
open QSR.Projection QSR.Projection.Gauged
variable {ι L : Type} [Field L] {T : Bridge ι L}
variable {c : Params ℝ ι} {b : Params L Unit}

def CR (T : Bridge ι L) (x : Series ℝ) (y : Series L) : Prop :=
  ∀ n i, T.rel (fun _ => x n i) (y n i)

theorem term_rel {x : ℝ} {y : L} (n i : ℕ) (h : T.rel (fun _ => x) y) :
    T.CR (term n i x) (term n i y) := by
  intro m j
  simp only [term]
  split
  · exact h
  · exact T.zero

theorem form_rel {d : ℕ} {x : Fin (d+1) → ℝ} {y : Fin (d+1) → L}
    (h : ∀ i, T.rel (fun _ => x i) (y i)) : T.CR (form d x) (form d y) := by
  intro m j
  simp only [form]
  split
  · split
    · exact h _
    · exact T.zero
  · exact T.zero

namespace CR
variable {x u : Series ℝ} {y v : Series L}

theorem add (a : T.CR x y) (b : T.CR u v) : T.CR (x+u) (y+v) :=
  fun n i => T.add (a n i) (b n i)

theorem sub (a : T.CR x y) (b : T.CR u v) : T.CR (x-u) (y-v) :=
  fun n i => T.sub (a n i) (b n i)

theorem neg (a : T.CR x y) : T.CR (-x) (-y) := fun n i => T.neg (a n i)

theorem mul (a : T.CR x y) {r : ℝ} {s : L} (b : T.rel (fun _ => r) s) :
    T.CR (fun n i => r*x n i) (fun n i => s*y n i) :=
  fun n i => T.mul b (a n i)

theorem prod (a : T.CR x y) (b : T.CR u v) :
    T.CR (conv (· * ·) x u) (conv (· * ·) y v) := by
  intro n i
  exact T.sum (Finset.range (n+1))
    (f := fun _ h => ∑ j ∈ Finset.range (i+1), x h j * u (n-h) (i-j))
    (fun h => T.sum (Finset.range (i+1)) (f := fun _ j => x h j * u (n-h) (i-j))
      (fun j => T.mul (a h j) (b (n-h) (i-j))))

end CR

namespace Data

theorem ψ_rel (h : T.Data c b) : T.CR (ψ c) (ψ b) :=
  (term_rel 2 0 (T.div h.b T.two (by intro; norm_num))).add
    (term_rel 2 2 (T.div h.a T.two (by intro; norm_num)))

theorem rate (h : T.Data c b) : T.rel (fun _ => c₁ c) (c₁ b) :=
  T.div (T.neg (T.add h.lam h.K₀)) T.two (by intro; norm_num)

theorem den (h : T.Data c b) : T.CR (density c) (density b) :=
  (((term_rel 0 0 T.one).sub (term_rel 1 0 T.one)).add (form_rel h.m₂)).add (form_rel h.m₃)

theorem cur (h : T.Data c b) : T.CR (current c) (current b) :=
  ((((h.den.add (term_rel 1 0 T.two)).add (form_rel h.p₂)).add
    (h.ψ_rel.mul h.rate)).add (form_rel h.f₃)).add (form_rel h.f₄)

theorem strength (h : T.Data c b) : T.CR (strengthPair c) (strengthPair b) :=
  ((term_rel 0 0 T.one).add (h.ψ_rel.mul h.rate)).add ((h.ψ_rel.prod h.ψ_rel).mul h.C₂)

theorem target (h : T.Data c b) : T.CR (curlTarget c) (curlTarget b) := by
  have sq : T.rel (fun _ => (c₁ c)^2) ((c₁ b)^2) := by
    simp only [pow_two]
    exact T.mul h.rate h.rate
  have pa := (term_rel 0 0 (T.sub (T.neg h.lam) h.rate)).add
    (h.ψ_rel.mul (T.sub (T.sub h.n₂ sq) (T.mul T.two h.C₂)))
  have ca := (term_rel 0 0 h.rate).add (h.ψ_rel.mul (T.mul T.two h.C₂))
  exact ((h.den.prod pa).add (h.cur.prod ca)).neg

theorem radial (h : T.Data c b) : T.CR (radialTarget c) (radialTarget b) := by
  intro n i
  simp only [radialTarget]
  split
  · exact T.div h.K₀ T.two (by intro; norm_num)
  · split
    · rename_i hi
      have four : T.rel (fun _ => 4) 4 := by simpa only [map_ofNat] using T.base 4
      apply T.div (h.target 2 (i-1)) (T.sub four (T.nat i))
      intro
      apply sub_ne_zero.mpr
      exact_mod_cast (show 4 ≠ i by omega)
    · exact T.zero

theorem inv_den (h : T.Data c b) : T.CR (invM c) (invM b) := by
  have e := term_rel 0 0 T.one
  have z := e.sub h.den
  exact ((e.add z).add (z.prod z)).add ((z.prod z).prod z)

theorem inv_complete (h : T.Data c b) : T.CR (invM4 c) (invM4 b) := by
  have z := (term_rel 0 0 T.one).sub h.den
  exact h.inv_den.add (((z.prod z).prod z).prod z)

end Data
end QSR.Integration.Transport.Bridge
