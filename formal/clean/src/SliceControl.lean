import Correlation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Explicit angular transport bound. All angular integrals are over the
normalized Haar measure. A single determinant bound works across slopes. -/
noncomputable section
namespace QSR.Slice
open MeasureTheory Set

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {D δ S k E : G → ℝ} {m K T : ℝ}

theorem multiplier (hd : Continuous D) (hf : Continuous δ) (hs : Continuous S)
    (split : ∀ y, δ y + D y * k y = S y) (hm : 0 < m)
    (lower : ∃ σ : ℝ, σ^2 = 1 ∧ ∀ y, m ≤ σ * k y)
    (cov : 4*m * |∫ y, D y * δ y ∂μ| ≤ m^2 * sq μ D + 4*T^2 * sq μ E) :
    m^2 * sq μ D ≤ 2*(sq μ S + T^2 * sq μ E) := by
  obtain ⟨σ,sgn,lo⟩ := lower
  have main (y : G) : 3*m^2*D y^2 + (4*m*σ)*(D y*δ y) ≤ 4*S y^2 := by
    have a := sq_nonneg (m*D y - 2*σ*S y)
    have b := mul_le_mul_of_nonneg_right (lo y) (show 0 ≤ m * D y ^ 2 by positivity)
    have e := congrArg (fun t : ℝ => t * (S y)^2) sgn
    have w := congrArg (fun t : ℝ => m*σ*D y*t) (split y)
    dsimp at e w
    linarith only [a,b,e,w]
  have ix := intC (μ:=μ) ((continuous_const (y:=3*m^2)).mul (hd.pow 2))
  have iy := intC (μ:=μ) ((continuous_const (y:=4*m*σ)).mul (hd.mul hf))
  have z := integral_mono (ix.add iy) (intC ((continuous_const (y:=(4:ℝ))).mul (hs.pow 2))) main
  simp only [Pi.add_apply] at z
  rw [integral_add ix iy,integral_const_mul,integral_const_mul,integral_const_mul] at z
  have aux (x : ℝ) : -(4*m*σ*x) ≤ 4*m*|x| := by
    have h : |σ| = 1 := by nlinarith [sq_abs σ,abs_nonneg σ]
    simpa [abs_mul,h,abs_of_pos hm] using neg_le_abs (4*m*σ*x)
  unfold sq at *
  linarith only [z,cov,aux (∫ y, D y*δ y ∂μ)]

theorem delta_bound (hd : Continuous D) (hf : Continuous δ) (hs : Continuous S)
    (split : ∀ y, δ y + D y * k y = S y)
    (upper : ∀ y, |k y| ≤ K) (μ : Measure G) [IsProbabilityMeasure μ] :
    sq μ δ ≤ 2*sq μ S + 2*K^2*sq μ D := by
  have main (y : G) : δ y ^ 2 ≤ 2 * S y ^ 2 + 2*K^2 * D y ^ 2 := by
    have hk := pow_le_pow_left₀ (abs_nonneg _) (upper y) 2
    rw [sq_abs] at hk
    rw [← split]
    nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (D y)),sq_nonneg (δ y+2*D y*k y)]
  unfold sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (intC (continuous_const.mul (hs.pow 2))) (intC (continuous_const.mul (hd.pow 2)))]
  exact integral_mono (intC (hf.pow 2))
    (intC ((continuous_const.mul (hs.pow 2)).add (continuous_const.mul (hd.pow 2)))) main

abbrev Torus := AddCircle (1:ℝ) × AddCircle (1:ℝ)
abbrev Dir := ℝ × ℝ
def haar : Measure Torus := Measure.addHaarMeasure ⊤
instance haarProb : IsProbabilityMeasure haar := ⟨Measure.addHaarMeasure_self⟩
instance haarLeft : haar.IsAddLeftInvariant := by
  unfold haar
  infer_instance
instance haarRight : haar.IsAddRightInvariant := inferInstance

def shift (b : Dir) (t : ℝ) : Torus := (↑(t*b.1),↑(t*b.2))
def det (b v : Dir) : ℝ := b.1*v.2-b.2*v.1

theorem reach_torus {D : Torus → ℝ} {b v : Dir} (nonzero : det b v ≠ 0)
    (cap : |v.1|+|v.2| ≤ T*|det b v|) (inv : ∀ y t, D (y+shift v t) = D y) :
    Reach D (shift b) T := by
  intro a
  have rep (w : AddCircle (1:ℝ)) : ∃ x : ℝ, x ∈ Ico 0 (0+1) ∧ (x : AddCircle (1:ℝ)) = w :=
    (AddCircle.coe_image_Ico_eq (1:ℝ) 0).symm.subset (mem_univ w)
  obtain ⟨x,hx,ax⟩ := rep a.1
  obtain ⟨y,hy,ay⟩ := rep a.2
  let t := (x*v.2-y*v.1)/det b v
  let u := (b.1*y-b.2*x)/det b v
  have ht : |t| ≤ T := by
    unfold t
    rw [abs_div, div_le_iff₀ (abs_pos.mpr nonzero)]
    refine (abs_sub _ _).trans (le_trans ?_ cap)
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
    nlinarith [hx.2,hy.2,abs_nonneg v.1,abs_nonneg v.2]
  have ha : a - shift b t = shift v u := by
    have ex : x - t*b.1 = u*v.1 := by
      unfold t u; field_simp; unfold det; ring
    have ey : y - t*b.2 = u*v.2 := by
      unfold t u; field_simp; unfold det; ring
    apply Prod.ext
    · simp only [Prod.fst_sub,shift,← ax,← AddCircle.coe_sub,ex]
    · simp only [Prod.snd_sub,shift,← ay,← AddCircle.coe_sub,ey]
  exact ⟨t,ht,fun w => by rw [ha]; exact inv w u⟩

/-- All data are on one torus of angular period one. E is Bδ.
The bounds m, K, T and L may be chosen uniformly on a collar. -/
structure Leaf (m K T L : ℝ) where
  b : Dir
  v : Dir
  D : Torus → ℝ
  k : Torus → ℝ
  δ : Torus → ℝ
  S : Torus → ℝ
  E : Torus → ℝ
  U : Torus → ℝ
  hd : Continuous D
  hf : Continuous δ
  hs : Continuous S
  he : Continuous E
  hu : Continuous U
  mean : ∫ y, δ y ∂haar = 0
  split : ∀ y, δ y + D y * k y = S y
  lower : ∃ σ : ℝ, σ^2 = 1 ∧ ∀ y, m ≤ σ * k y
  upper : ∀ y, |k y| ≤ K
  regular : det b v ≠ 0
  cap : |v.1|+|v.2| ≤ T*|det b v|
  inv : ∀ y t, D (y+shift v t) = D y
  derivative : ∀ y t, HasDerivAt (fun x => δ (y+shift b x)) (E (y+shift b t)) t
  geometry : ∀ y, S y ^ 2 + T^2*E y ^ 2 ≤ L * U y ^ 2

variable {L : ℝ}

theorem Leaf.control (l : Leaf m K T L) (hm : 0 < m) :
    m^2 * sq haar l.D ≤ 2*L*sq haar l.U ∧
    sq haar l.δ ≤ ((2+4*K^2/m^2)*L) * sq haar l.U := by
  have cov := correlation_bound l.hd l.hf l.he l.mean (B:=shift l.b)
    (by simp [shift,AddCircle.coe_zero]) l.derivative (reach_torus l.regular l.cap l.inv) hm.le
  have bound := multiplier l.hd l.hf l.hs l.split hm l.lower cov
  have aux : sq haar l.S + T^2 * sq haar l.E ≤ L * sq haar l.U := by
    unfold sq
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (intC (l.hs.pow 2)) (intC (continuous_const.mul (l.he.pow 2)))]
    exact integral_mono (intC ((l.hs.pow 2).add (continuous_const.mul (l.he.pow 2))))
      (intC (continuous_const.mul (l.hu.pow 2))) l.geometry
  have s := sq_pos haar l.E
  have sd := delta_bound l.hd l.hf l.hs l.split l.upper haar
  have b : m^2 * sq haar l.D ≤ 2*L*sq haar l.U := by linarith only [aux,bound]
  refine ⟨b,sd.trans ?_⟩
  have sl : sq haar l.S ≤ L*sq haar l.U := by
    linarith only [aux,mul_nonneg (sq_nonneg T) s]
  field_simp
  apply (le_div_iff₀ (pow_pos hm 2)).2
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg K),mul_le_mul_of_nonneg_left sl (sq_nonneg m)]

end QSR.Slice
