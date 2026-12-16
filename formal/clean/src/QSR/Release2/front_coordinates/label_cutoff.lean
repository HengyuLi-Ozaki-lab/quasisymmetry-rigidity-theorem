import QSR.Release2.front_coupling.slice_crossing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A tube cutoff constant along full angular circles. On the known side every jet
vanishes; on the unknown side all product commutators are below a strict weight gap. -/
noncomputable section
namespace QSR.FrontCutoff
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Set Metric Filter
open scoped Topology ContDiff

def tagBump (a : ℝ) (ha : 0<a) : ContDiffBump (0:ℝ×ℝ) :=
  ⟨a,2*a,ha,by linarith⟩

def cutoff (r l : Smooth) {a : ℝ} (ha : 0<a) : Smooth :=
  ⟨fun x => tagBump a ha (r x,l x), (tagBump a ha).contDiff.comp (r.regular.prodMk l.regular)⟩

def tagPhase (lam e : ℝ) (r l : Smooth) : Smooth :=
  expScale (-lam) (r+cn e*square l)

def edgeWeight (lam e a : ℝ) := Real.exp (-lam*min a (e*a^2))

theorem strict_gap {e a lam : ℝ} (lp : 0<lam) (ep : 0<e) (ap : 0<a) :
    edgeWeight lam e a<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos lp)
      (lt_min ap (mul_pos ep (sq_pos_of_pos ap))))

theorem high_weight_core {e a lam : ℝ} (lp : 0<lam) (ep : 0<e) (ap : 0<a) (r l : Smooth)
    {x : V} (high : edgeWeight lam e a<tagPhase lam e r l x) (rn : 0≤r x) :
    (r x,l x)∈ball (0:ℝ×ℝ) a := by
  change Real.exp (-lam*min a (e*a^2))<Real.exp (-lam*(r x+e*(l x*l x))) at high
  have inside : r x+e*(l x)^2<min a (e*a^2) := by
    have := (mul_lt_mul_left_of_neg (neg_neg_of_pos lp)).mp (Real.exp_lt_exp.mp high)
    simpa only [pow_two] using this
  have rlo := inside.trans_le (min_le_left ..)
  have llo := inside.trans_le (min_le_right ..)
  have s : (l x)^2<a^2 := (mul_lt_mul_left ep).mp ((le_add_of_nonneg_left rn).trans_lt llo)
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt]
  exact ⟨⟨by linarith,by nlinarith [mul_nonneg ep.le (sq_nonneg (l x))]⟩,
    abs_lt_of_sq_lt_sq' s ap.le⟩

theorem cutoff_one_germ {a : ℝ} (ap : 0<a) (r l : Smooth) {x : V} (inside : (r x,l x)∈ball (0:ℝ×ℝ) a) :
    (cutoff r l ap).value =ᶠ[𝓝 x] fun _ => 1 := by
  have near := (r.regular.continuous.continuousAt.prodMk l.regular.continuous.continuousAt).eventually (isOpen_ball.mem_nhds inside)
  filter_upwards [near] with z hz using (tagBump a ap).one_of_mem_closedBall (ball_subset_closedBall hz)

theorem cutoff_outer {a : ℝ} (ap : 0<a) (r l : Smooth) {x : V} (far : 2*a≤‖(r x,l x)‖) :
    cutoff r l ap x=0 := (tagBump a ap).zero_of_le_dist (by simpa [tagBump,dist_zero_right] using far)

private theorem germ_D {f g : Smooth} {x : V} (h : f.value =ᶠ[𝓝 x] g.value) (i : Fin 3) :
    (D i f).value =ᶠ[𝓝 x] (D i g).value := by
  filter_upwards [h.eventuallyEq_nhds] with z hz using DFunLike.congr_fun hz.fderiv_eq (basisVec i)
private theorem germ_lap {f g : Smooth} {x : V} (h : f.value =ᶠ[𝓝 x] g.value) :
    lap f x=lap g x := by
  simp only [lap,total_val]
  exact Finset.sum_congr rfl fun i _ => (germ_D (germ_D h i) i).self_of_nhds
private theorem lap_cn (s : ℝ) (x : V) : lap (cn s) x=0 := by
  simp only [lap,total_val]
  apply Finset.sum_eq_zero; intro i _
  have z : (D i (cn s)).value =ᶠ[𝓝 x] 0 := Eventually.of_forall fun y => D_cn i s y
  change fderiv ℝ (D i (cn s)).value x _=0
  rw [z.fderiv_eq]; simp

/-- Both full Cartesian product errors vanish pointwise on the high-weight region.
The lower side is known to be zero; at its boundary the squared tag supplies the gap. -/
theorem cutoff_errors_below {e a lam : ℝ} (lp : 0<lam) (ep : 0<e) (ap : 0<a)
    (r l f : Smooth) (known : ∀ z,r z<0 → f z=0) {x : V} (high : edgeWeight lam e a<tagPhase lam e r l x) :
    let χ := cutoff r l ap
    lap (χ*f) x-χ x*lap f x=0 ∧ ∀ i,D i (χ*f) x-χ x*D i f x=0 := by
  intro χ
  by_cases side : 0≤r x
  · have one := cutoff_one_germ ap r l (high_weight_core lp ep ap r l high side)
    have agree : (χ*f).value =ᶠ[𝓝 x] f.value := by
      filter_upwards [one] with y hy
      change cutoff r l ap y*f y=f y
      rw [show cutoff r l ap y=1 from hy,one_mul]
    have here : χ x=1 := one.self_of_nhds
    exact ⟨by rw [germ_lap agree,here,one_mul,sub_self],fun i => by
      rw [show D i (χ*f) x=D i f x from (germ_D agree i).self_of_nhds,here,one_mul,sub_self]⟩
  · have neg := lt_of_not_ge side
    have zero : f.value =ᶠ[𝓝 x] (cn 0).value :=
      (r.regular.continuous.continuousAt.eventually (Iio_mem_nhds neg)).mono fun y hy => known y hy
    have prod : (χ*f).value =ᶠ[𝓝 x] (cn 0).value := by
      filter_upwards [zero] with y hy
      change χ y*f y=0
      rw [show f y=0 from hy,mul_zero]
    exact ⟨by rw [germ_lap prod,germ_lap zero,lap_cn,mul_zero,sub_self],
      fun i => by rw [show D i (χ*f) x=D i (cn 0) x from (germ_D prod i).self_of_nhds,
        show D i f x=D i (cn 0) x from (germ_D zero i).self_of_nhds,D_cn,mul_zero,sub_self]⟩

#print axioms cutoff_errors_below
end QSR.FrontCutoff
