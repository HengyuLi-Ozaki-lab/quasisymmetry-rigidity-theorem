import DCBounds
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1200000
variable {K : Set V} {f g p : Smooth} {i : Idx} {t h r : ℝ}

theorem segment (st : Stable t h p K) (hf : Small K f) (hh : 0 ≤ h)
    (i : Idx) (x : V) (g : ℝ → ℝ) (cg : Continuous g) (bg : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ 1) :
    (expScale t p x * ∫ s in (0:ℝ)..1, g s * f (x+jump i h s))^2 ≤
      4*(∫ s in (0:ℝ)..1,val t p f (x+jump i h s)) := by
  have cv : Continuous (fun s => x+jump i h s) := by unfold jump; fun_prop
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply jensen01 (continuous_const.mul (cg.mul (f.regular.continuous.comp cv)))
    (continuous_const.mul ((val_cts ..).comp cv))
  intro s hs
  have a := st.compare hf x (x+jump i h s) (by rw [dist_self_add_right]; exact jump_norm i hh hs)
  have z := pow_le_pow_left₀ (abs_nonneg _) (bg s hs) 2
  rw [sq_abs,one_pow] at z
  apply le_trans _ a
  simp only [Function.comp_apply]
  nlinarith only [mul_le_mul_of_nonneg_right z (sq_nonneg (expScale t p x*f (x+jump i h s)))]

theorem contract (st : Stable t h p K) (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (i : Idx) : mass t p (av i h f) ≤ 4*mass t p f := by
  apply av_sq k hf ((hf.av i hh).cs k.cthickening) hh i
  intro x
  simpa only [val,av,one_mul] using segment st hf hh i x (fun _ => 1)
    continuous_const (by simp)

theorem near (st : Stable t h p K) (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (i : Idx) : mass t p (av i h f - f) ≤ 4*h^2*mass t p (D i f) := by
  apply av_sq k (hf.diff i) (CS_sub ((hf.av i hh).cs k.cthickening) (hf.cs k)) hh i
  intro x
  have a := segment st (hf.diff i) hh i x (fun s => 1-s) (by fun_prop)
    (fun s hs => by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])
  unfold val at *
  rw [difference]
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg h)]

theorem edge (st : Stable t h p K) (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (i : Idx) : h^2*mass t p (D i (av i h f)) ≤ 10*mass t p f := by
  let v := jump i h 1
  have iv := val_int t p (hf.cs k)
  have it : Integrable (fun x => val t p f (x+v)) volume := iv.comp_add_right v
  have iw := val_int t p (CS_D ((hf.av i hh).cs k.cthickening) i)
  have point (x : V) : h^2 * val t p (D i (av i h f)) x ≤
      8*val t p f (x+v) + 2*val t p f x := by
    have a := st.compare hf x (x+v) (by rw [dist_self_add_right]; exact jump_norm i hh ⟨zero_le_one,le_rfl⟩)
    unfold val at *
    have b : h^2 * (expScale t p x * D i (av i h f) x)^2 =
        (expScale t p x*(f (x+v)-f x))^2 := by
      unfold v
      rw [← endpoint]
      ring
    nlinarith only [b,a,sq_nonneg (expScale t p x*(f (x+v)+f x))]
  have r := integral_mono (iw.const_mul (h^2)) ((it.const_mul 8).add (iv.const_mul 2)) point
  rw [integral_const_mul,integral_add' (it.const_mul 8) (iv.const_mul 2),
    integral_const_mul,integral_const_mul,integral_add_right_eq_self (val t p f) v] at r
  simp only [mass_eq]
  linarith

end QSR.DC
