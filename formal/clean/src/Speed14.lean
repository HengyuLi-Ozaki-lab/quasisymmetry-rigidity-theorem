import AnalyticExtension

/-! A real periodic observable has no autonomous rational velocity.
The proof uses a primitive of the scalar product of numerator and denominator.
No division by a polynomial or local inverse of the observable is used. -/
noncomputable section
namespace QSR.Integration.Ord
open Polynomial Set MeasureTheory Filter
open scoped Topology

theorem primitive_constant {g : ℝ → ℝ} {d : ℝ} (hp : Function.Periodic g d)
    (hd : 0 < d) (mono : Monotone g) : g = fun _ => g 0 := by
  have le (s t : ℝ) : g s ≤ g t := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((s-t)/d)
    have hx := (div_lt_iff₀ hd).mp hn
    exact (mono (show s ≤ t + n*d by linarith)).trans_eq (hp.nat_mul n t)
  exact funext fun x => le_antisymm (le _ _) (le _ _)

theorem autonomous_zero {f : ℝ → ℝ} {d : ℝ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f d) (hd : 0 < d) (p q : ℝ → ℂ)
    (cp : Continuous p) (cq : Continuous q)
    (h : ∀ x, q (f x) * ↑(deriv f x) = p (f x)) : ∀ x, p (f x) = 0 := by
  let w (y : ℝ) := (p y).re * (q y).re + (p y).im * (q y).im
  have cw : Continuous w :=
    ((Complex.continuous_re.comp cp).mul (Complex.continuous_re.comp cq)).add
      ((Complex.continuous_im.comp cp).mul (Complex.continuous_im.comp cq))
  let G (y : ℝ) := ∫ r in (0:ℝ)..y, w r
  have dr (y : ℝ) : HasDerivAt G (w y) y :=
    intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable _ _)
      cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  have dv (x : ℝ) : HasDerivAt (G ∘ f) (Complex.normSq (p (f x))) x := by
    have val : w (f x) * deriv f x = Complex.normSq (p (f x)) := by
      simp only [w,← h x,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [← val]
    exact (dr (f x)).comp x (hf x).hasDerivAt
  have mono : Monotone (G ∘ f) := monotone_of_deriv_nonneg
    (fun x => (dv x).differentiableAt) (fun x => (dv x).deriv.symm ▸ Complex.normSq_nonneg _)
  have const := primitive_constant (g:=G ∘ f) (fun x => congrArg G (hp x)) hd mono
  intro x
  apply Complex.normSq_eq_zero.mp
  rw [← (dv x).deriv,const]
  exact deriv_const _ _

def RationalSpeed (f : ℝ → ℝ) : Prop :=
  ∃ P Q : ℂ[X], Q ≠ 0 ∧ ∀ s, Q.eval (f s : ℂ) * ↑(deriv f s) = P.eval (f s : ℂ)

theorem periodic_relation {f : ℝ → ℝ} {d : ℝ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f d) (hd : 0 < d) (free : FreeArc f)
    (P Q : ℂ[X]) (h : ∀ s, Q.eval (f s : ℂ) * ↑(deriv f s) = P.eval (f s : ℂ)) :
    P = 0 ∧ Q = 0 := by
  have z := autonomous_zero hf hp hd (fun t => P.eval (t : ℂ)) (fun t => Q.eval (t : ℂ))
    (P.continuous.comp Complex.continuous_ofReal) (Q.continuous.comp Complex.continuous_ofReal) h
  have inj := (free univ isOpen_univ univ_nonempty).2
  refine ⟨inj P (fun s _ => z s),inj Q ?_⟩
  intro s _
  by_contra hn
  have cc : Continuous (fun x => Q.eval (f x : ℂ)) :=
    Q.continuous.comp (Complex.continuous_ofReal.comp hf.continuous)
  obtain ⟨a,b,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cc.continuousAt.eventually_ne hn)
  have dz : EqOn (deriv f) 0 (Ioo a b) := by
    intro t ht
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp ((h t).trans (z t))).resolve_left (sub ht))
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    hf.differentiableOn dz
  exact (free _ isOpen_Ioo ⟨s,mem⟩).1 ((finite_singleton c).subset (by
    rintro _ ⟨t,ht,rfl⟩
    exact hc t ht))

theorem FreeArc.no_rational {f : ℝ → ℝ} {d : ℝ} (free : FreeArc f) (hf : Differentiable ℝ f)
    (hp : Function.Periodic f d) (hd : 0 < d) : ¬ RationalSpeed f := by
  rintro ⟨p,q,nz,e⟩
  exact nz (periodic_relation hf hp hd free p q e).2

end QSR.Integration.Ord
