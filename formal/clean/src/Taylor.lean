import TensorBridge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace QSR.Projection.Gauged.Taylor
open scoped Topology ContDiff
open Filter Finset

abbrev Plane := ℝ × ℝ
def smooth (f : Plane → ℝ) := ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ f z
def partialD (v : Plane) (f : Plane → ℝ) (z : Plane) := fderiv ℝ f z v
def layer (v : Plane) (n : ℕ) (f : Plane → ℝ) (z : Plane) :=
  (partialD v)^[n] f z / (n.factorial : ℝ)
def coeff (f : Plane → ℝ) : Series ℝ := fun n i =>
  if i ≤ n then layer (1,0) (n-i) (layer (0,1) i f) 0 else 0

variable {f g : Plane → ℝ} {v : Plane}

lemma smooth.D (hf : smooth f) (v : Plane) : smooth (partialD v f) := by
  filter_upwards [hf] with z h
  exact (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

lemma smooth.iter (hf : smooth f) (v : Plane) (n : ℕ) :
    smooth ((partialD v)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.D v

lemma smooth.jet (hf : smooth f) (v : Plane) (n : ℕ) :
    smooth (layer v n f) := by
  filter_upwards [hf.iter v n] with z h
  exact h.div_const _

lemma smooth.prod (hf : smooth f) (hg : smooth g) : smooth (f*g) := by
  filter_upwards [hf,hg] with z h k
  exact h.mul k

lemma smooth.plus (hf : smooth f) (hg : smooth g) : smooth (f+g) := by
  filter_upwards [hf,hg] with z h k
  exact h.add k

lemma smooth.sum (F : ℕ → Plane → ℝ) (h : ∀ i, smooth (F i)) (n : ℕ) :
    smooth (∑ i ∈ range n, F i) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    exact Eventually.of_forall (fun _ => contDiffAt_const)
  | succ n ih =>
    rw [sum_range_succ]
    exact ih.plus (h n)

lemma D_congr (h : f =ᶠ[𝓝 0] g) (v : Plane) :
    partialD v f =ᶠ[𝓝 0] partialD v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z he
  simp [partialD, he]

lemma iter_congr (h : f =ᶠ[𝓝 0] g) (v : Plane) (n : ℕ) :
    (partialD v)^[n] f =ᶠ[𝓝 0] (partialD v)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact D_congr ih v

lemma layer_congr (h : f =ᶠ[𝓝 0] g) (v : Plane) (n : ℕ) :
    layer v n f =ᶠ[𝓝 0] layer v n g := by
  filter_upwards [iter_congr h v n] with z he
  simp [layer, he]

lemma D_add (hf : smooth f) (hg : smooth g) (v : Plane) :
    partialD v (f+g) =ᶠ[𝓝 0] partialD v f + partialD v g := by
  filter_upwards [hf,hg] with z h k
  change fderiv ℝ (fun x => f x + g x) z v = _
  rw [fderiv_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp))]
  rfl

lemma D_mul (hf : smooth f) (hg : smooth g) (v : Plane) :
    partialD v (f*g) =ᶠ[𝓝 0] partialD v f * g + f * partialD v g := by
  filter_upwards [hf,hg] with z h k
  change fderiv ℝ (fun x => f x * g x) z v = _
  rw [fderiv_mul (h.differentiableAt (by simp)) (k.differentiableAt (by simp))]
  simp [partialD]
  ring

lemma layer_add (hf : smooth f) (hg : smooth g) (v : Plane) (n : ℕ) :
    layer v n (f+g) =ᶠ[𝓝 0] layer v n f + layer v n g := by
  have h : (partialD v)^[n] (f+g) =ᶠ[𝓝 0] (partialD v)^[n] f + (partialD v)^[n] g := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (D_congr ih v).trans (D_add (hf.iter v n) (hg.iter v n) v)
  filter_upwards [h] with z he
  simp [layer, he, add_div]

lemma layer_shift (v : Plane) (n : ℕ) (f : Plane → ℝ) (z : Plane) :
    layer v n (partialD v f) z = ((n:ℝ)+1) * layer v (n+1) f z := by
  simp only [layer, Function.iterate_succ_apply, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private lemma weights (n : ℕ) (a b : ℕ → ℝ) :
    ((n:ℝ)+1) * (∑ i ∈ range (n+2), a i * b (n+1-i)) =
    (∑ i ∈ range (n+1), ((i:ℝ)+1) * a (i+1) * b (n-i)) +
    (∑ i ∈ range (n+1), a i * (((n-i:ℕ):ℝ)+1) * b (n-i+1)) := by
  trans (∑ i ∈ range (n+2), (i:ℝ) * a i * b (n+1-i)) +
    (∑ i ∈ range (n+2), a i * ((n:ℝ)+1-i) * b (n+1-i))
  · rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · congr 1
    · rw [sum_range_succ']
      simp
    · rw [sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro i hi
      have he : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Nat.cast_sub he, show n+1-i=n-i+1 by omega]
      ring

lemma layer_mul (hf : smooth f) (hg : smooth g) (v : Plane) (n : ℕ) :
    layer v n (f*g) =ᶠ[𝓝 0]
      ∑ i ∈ range (n+1), layer v i f * layer v (n-i) g := by
  induction n generalizing f g with
  | zero =>
    apply Eventually.of_forall
    intro z
    simp [layer]
  | succ n ih =>
    have he := (layer_congr (D_mul hf hg v) v n).trans
      (layer_add ((hf.D v).prod hg) (hf.prod (hg.D v)) v n)
    filter_upwards [he, ih (hf.D v) hg, ih hf (hg.D v)] with z hz h1 h2
    have hne : (n:ℝ)+1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    simp only [Pi.add_apply, h1, h2, sum_apply, Pi.mul_apply, layer_shift] at hz ⊢
    rw [hz, weights n (fun j => layer v j f z) (fun j => layer v j g z)]
    simp only [mul_assoc]

lemma layer_sum (v : Plane) (n : ℕ) (F : ℕ → Plane → ℝ)
    (h : ∀ i, smooth (F i)) (m : ℕ) :
    layer v n (∑ i ∈ range m, F i) =ᶠ[𝓝 0] ∑ i ∈ range m, layer v n (F i) := by
  induction m with
  | zero =>
    have hzero : smooth (0 : Plane → ℝ) := Eventually.of_forall (fun _ => contDiffAt_const)
    simp only [range_zero, sum_empty]
    have eq := layer_add hzero hzero v n
    simp only [add_zero] at eq
    filter_upwards [eq] with z he
    simp at he
    exact he
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (layer_add (smooth.sum F h m) (h m) v n).trans
      (ih.add EventuallyEq.rfl)

theorem support (f : Plane → ℝ) {n i : ℕ} (h : n < i) : coeff f n i = 0 := by
  simp [coeff, Nat.not_le.mpr h]

theorem congr (h : f =ᶠ[𝓝 0] g) : coeff f = coeff g := by
  funext n i
  simp [coeff, (layer_congr (layer_congr h (0,1) i) (1,0) (n-i)).eq_of_nhds]

theorem add (hf : smooth f) (hg : smooth g) :
    coeff (f+g) = coeff f + coeff g := by
  funext n i
  have he := (layer_congr (layer_add hf hg (0,1) i) (1,0) (n-i)).trans
    (layer_add (hf.jet (0,1) i) (hg.jet (0,1) i) (1,0) (n-i))
  by_cases hi : i ≤ n
  · simpa [coeff, hi] using he.eq_of_nhds
  · simp [coeff, hi]

private lemma rectangle (hf : smooth f) (hg : smooth g) {n i : ℕ} (hi : i ≤ n) :
    coeff (f*g) n i =
      ∑ j ∈ range (i+1), ∑ x ∈ range (n-i+1),
        layer (1,0) x (layer (0,1) j f) 0 *
        layer (1,0) (n-i-x) (layer (0,1) (i-j) g) 0 := by
  have h := (layer_congr (layer_mul hf hg (0,1) i) (1,0) (n-i)).trans
    (layer_sum _ _ _ (fun j => (hf.jet (0,1) j).prod (hg.jet (0,1) (i-j))) (i+1))
  rw [coeff, if_pos hi, h.eq_of_nhds, sum_apply]
  apply sum_congr rfl
  intro j _
  simpa only [sum_apply, Pi.mul_apply] using
    (layer_mul (hf.jet (0,1) j) (hg.jet (0,1) (i-j)) (1,0) (n-i)).eq_of_nhds

private lemma diagonal (f g : Plane → ℝ) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    (∑ h ∈ range (n+1), coeff f h j * coeff g (n-h) (i-j)) =
      ∑ x ∈ range (n-i+1),
        layer (1,0) x (layer (0,1) j f) 0 *
        layer (1,0) (n-i-x) (layer (0,1) (i-j) g) 0 := by
  trans ∑ h ∈ Ico j (j+(n-i+1)), coeff f h j * coeff g (n-h) (i-j)
  · symm
    apply sum_subset
    · intro h hh
      rw [mem_Ico] at hh
      rw [mem_range]
      omega
    · intro h hh hne
      simp only [mem_range] at hh
      simp only [mem_Ico] at hne
      by_cases h1 : h < j
      · simp [support f h1]
      · simp [support g (show n-h < i-j by omega)]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro x hx
    have := mem_range.mp hx
    simp [coeff, show j ≤ j+x by omega, show i-j ≤ n-(j+x) by omega,
      show n-(j+x)-(i-j) = n-i-x by omega]

/-- Coefficients of a product in a neighbourhood of the origin. -/
theorem mul (hf : smooth f) (hg : smooth g) :
    coeff (f*g) = conv (· * ·) (coeff f) (coeff g) := by
  funext n i
  unfold conv
  rw [sum_comm]
  by_cases hi : i ≤ n
  · rw [rectangle hf hg hi]
    apply sum_congr rfl
    intro j hj
    exact (diagonal f g hi (Nat.le_of_lt_succ (mem_range.mp hj))).symm
  · rw [support _ (Nat.lt_of_not_ge hi)]
    symm
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    apply sum_eq_zero
    intro h hh
    have := mem_range.mp hh
    by_cases h1 : h < j
    · simp [support f h1]
    · simp [support g (show n-h < i-j by omega)]

lemma D_const_mul (hf : smooth f) (v : Plane) (c : ℝ) :
    partialD v (fun z => c*f z) =ᶠ[𝓝 0] fun z => c*partialD v f z := by
  filter_upwards [hf] with z h
  simp [partialD, fderiv_const_mul (h.differentiableAt (by simp)) c]

lemma layer_const_mul (hf : smooth f) (v : Plane) (n : ℕ) (c : ℝ) :
    layer v n (fun z => c*f z) =ᶠ[𝓝 0] fun z => c*layer v n f z := by
  have h : (partialD v)^[n] (fun z => c*f z) =ᶠ[𝓝 0] fun z =>
      c*(partialD v)^[n] f z := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (D_congr ih v).trans (D_const_mul (hf.iter v n) v c)
  filter_upwards [h] with z he
  simp [layer, he, mul_div_assoc]

theorem const_mul (hf : smooth f) (c : ℝ) :
    coeff (fun z => c*f z) = fun n i => c*coeff f n i := by
  funext n i
  have he := (layer_congr (layer_const_mul hf (0,1) i c) (1,0) (n-i)).trans
    (layer_const_mul (hf.jet (0,1) i) (1,0) (n-i) c)
  by_cases hi : i ≤ n
  · simpa [coeff, hi] using he.eq_of_nhds
  · simp [coeff, hi]

theorem sub (hf : smooth f) (hg : smooth g) :
    coeff (f-g) = coeff f - coeff g := by
  have h : smooth (fun z => (-1:ℝ)*g z) := by
    filter_upwards [hg] with z hz
    exact contDiffAt_const.mul hz
  rw [show f-g=f+(fun z => (-1:ℝ)*g z) by ext; simp [sub_eq_add_neg], add hf h,
    const_mul hg]
  ext
  simp [sub_eq_add_neg]

private theorem snd_eq {z : Plane} (hf : ContDiffAt ℝ ∞ f z) (v w : Plane) :
    partialD v (partialD w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma D_comm (hf : smooth f) (v w : Plane) :
    partialD v (partialD w f) =ᶠ[𝓝 0] partialD w (partialD v f) := by
  filter_upwards [hf] with z hz
  rw [snd_eq hz, snd_eq hz]
  exact (hz.of_le (m := 2) (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).isSymmSndFDerivAt (by simp) v w

lemma layer_comm (hf : smooth f) (v w : Plane) (n : ℕ) :
    layer w n (partialD v f) =ᶠ[𝓝 0] partialD v (layer w n f) := by
  have h : (partialD w)^[n] (partialD v f) =ᶠ[𝓝 0] partialD v ((partialD w)^[n] f) := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (D_congr ih w).trans (D_comm (hf.iter w n) w v)
  have div : layer w n f = fun z => (n.factorial:ℝ)⁻¹ * (partialD w)^[n] f z := by
    ext
    simp [layer, div_eq_mul_inv, mul_comm]
  rw [div]
  filter_upwards [h, D_const_mul (hf.iter w n) v (n.factorial:ℝ)⁻¹] with z hz hc
  rw [hc]
  simp [layer, hz, div_eq_mul_inv, mul_comm]

theorem deriv_X (hf : smooth f) (n i : ℕ) :
    coeff (partialD (1,0) f) n i = ((n:ℝ)+1-i) * coeff f (n+1) i := by
  by_cases hi : i ≤ n
  · simp only [coeff, if_pos hi, if_pos (Nat.le_succ_of_le hi)]
    rw [(layer_congr (layer_comm hf (1,0) (0,1) i) (1,0) (n-i)).eq_of_nhds,
      layer_shift, Nat.cast_sub hi, show n+1-i=n-i+1 by omega]
    ring
  · by_cases he : i = n+1
    · subst i
      simp [coeff]
    · simp [support _ (show n < i by omega), support _ (show n+1 < i by omega)]

theorem deriv_Y (hf : smooth f) (n i : ℕ) :
    coeff (partialD (0,1) f) n i = ((i:ℝ)+1) * coeff f (n+1) (i+1) := by
  by_cases hi : i ≤ n
  · simp only [coeff, if_pos hi, if_pos (Nat.succ_le_succ hi), Nat.succ_sub_succ_eq_sub]
    rw [show layer (0,1) i (partialD (0,1) f) =
          fun z => ((i:ℝ)+1)*layer (0,1) (i+1) f z by
            funext z; exact layer_shift _ _ _ _]
    exact (layer_const_mul (hf.jet (0,1) (i+1)) (1,0) (n-i) _).eq_of_nhds
  · simp [support _ (show n < i by omega), support _ (show n+1 < i+1 by omega)]

/-! ## Coefficients of vectors represented in a fixed frame -/

abbrev Triple := Plane → Vec ℝ

def smoothVec (F : Triple) : Prop :=
  smooth (fun z => (F z).1) ∧ smooth (fun z => (F z).2.1) ∧ smooth (fun z => (F z).2.2)

def vecCoeff (F : Triple) : Series (Vec ℝ) := fun n i =>
  (coeff (fun z => (F z).1) n i,
   coeff (fun z => (F z).2.1) n i,
   coeff (fun z => (F z).2.2) n i)

def vecD (v : Plane) (F : Triple) : Triple := fun z =>
  (partialD v (fun y => (F y).1) z,
   partialD v (fun y => (F y).2.1) z,
   partialD v (fun y => (F y).2.2) z)

variable {F G : Triple}

theorem vec_X (h : smoothVec F) :
    vecCoeff (vecD (1,0) F) = dX (vecCoeff F) := by
  funext n i
  simp only [vecCoeff, vecD, dX, scale, deriv_X h.1, deriv_X h.2.1, deriv_X h.2.2]

theorem vec_Y (h : smoothVec F) :
    vecCoeff (vecD (0,1) F) = dY (vecCoeff F) := by
  funext n i
  simp only [vecCoeff, vecD, dY, scale, deriv_Y h.1, deriv_Y h.2.1, deriv_Y h.2.2]

private theorem triple_sum (n : ℕ) (x y z : ℕ → ℝ) :
    (∑ i ∈ range n, (x i, y i, z i)) =
      ((∑ i ∈ range n, x i), (∑ i ∈ range n, y i), (∑ i ∈ range n, z i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, ih]
    rfl

theorem vec_scale (hf : smooth f) (h : smoothVec F) :
    vecCoeff (fun z => scale (f z) (F z)) = conv scale (coeff f) (vecCoeff F) := by
  funext n i
  have hx := mul hf h.1
  have hy := mul hf h.2.1
  have hz := mul hf h.2.2
  simp only [Pi.mul_def] at hx hy hz
  simp only [vecCoeff, scale, hx, hy, hz, conv, triple_sum]

theorem vec_dot (h : smoothVec F) (k : smoothVec G) :
    coeff (fun z => dot (F z) (G z)) = conv dot (vecCoeff F) (vecCoeff G) := by
  funext n i
  have he := add ((h.1.prod k.1).plus (h.2.1.prod k.2.1)) (h.2.2.prod k.2.2)
  rw [add (h.1.prod k.1) (h.2.1.prod k.2.1), mul h.1 k.1, mul h.2.1 k.2.1,
    mul h.2.2 k.2.2] at he
  simp only [Pi.mul_def, Pi.add_def] at he
  simp only [dot, he, vecCoeff, conv, sum_add_distrib]

private theorem skew {a b c d : Plane → ℝ}
    (ha : smooth a) (hb : smooth b) (hc : smooth c) (hd : smooth d) :
    coeff (fun z => a z * b z - c z * d z) =
      conv (· * ·) (coeff a) (coeff b) - conv (· * ·) (coeff c) (coeff d) := by
  rw [← mul ha hb, ← mul hc hd]
  exact sub (ha.prod hb) (hc.prod hd)

theorem vec_cross (h : smoothVec F) (k : smoothVec G) :
    vecCoeff (fun z => cross (F z) (G z)) = conv cross (vecCoeff F) (vecCoeff G) := by
  funext n i
  simp only [vecCoeff, cross, skew h.2.1 k.2.2 h.2.2 k.2.1,
    skew h.2.2 k.1 h.1 k.2.2, skew h.1 k.2.1 h.2.1 k.1,
    conv, triple_sum, sum_sub_distrib, Pi.sub_apply]

lemma smooth.minus (hf : smooth f) (hg : smooth g) : smooth (f-g) := by
  filter_upwards [hf,hg] with z h k
  exact h.sub k

lemma smoothVec.D (h : smoothVec F) (v : Plane) : smoothVec (vecD v F) :=
  ⟨h.1.D v,h.2.1.D v,h.2.2.D v⟩

lemma smoothVec.plus (h : smoothVec F) (k : smoothVec G) : smoothVec (F+G) :=
  ⟨h.1.plus k.1,h.2.1.plus k.2.1,h.2.2.plus k.2.2⟩

lemma smoothVec.minus (h : smoothVec F) (k : smoothVec G) : smoothVec (F-G) :=
  ⟨h.1.minus k.1,h.2.1.minus k.2.1,h.2.2.minus k.2.2⟩

lemma smoothVec.scale (h : smoothVec F) (hf : smooth f) :
    smoothVec (fun z => scale (f z) (F z)) :=
  ⟨hf.prod h.1,hf.prod h.2.1,hf.prod h.2.2⟩

lemma smoothVec.cross (h : smoothVec F) (k : smoothVec G) :
    smoothVec (fun z => cross (F z) (G z)) :=
  ⟨(h.2.1.prod k.2.2).minus (h.2.2.prod k.2.1),
   (h.2.2.prod k.1).minus (h.1.prod k.2.2),
   (h.1.prod k.2.1).minus (h.2.1.prod k.1)⟩

lemma smoothVec.dot (h : smoothVec F) (k : smoothVec G) :
    smooth (fun z => dot (F z) (G z)) :=
  ((h.1.prod k.1).plus (h.2.1.prod k.2.1)).plus (h.2.2.prod k.2.2)

theorem vec_add (h : smoothVec F) (k : smoothVec G) :
    vecCoeff (F+G) = vecCoeff F + vecCoeff G := by
  funext n i
  exact Prod.ext (congrFun (congrFun (add h.1 k.1) n) i)
    (Prod.ext (congrFun (congrFun (add h.2.1 k.2.1) n) i)
      (congrFun (congrFun (add h.2.2 k.2.2) n) i))

theorem vec_sub (h : smoothVec F) (k : smoothVec G) :
    vecCoeff (F-G) = vecCoeff F - vecCoeff G := by
  funext n i
  exact Prod.ext (congrFun (congrFun (sub h.1 k.1) n) i)
    (Prod.ext (congrFun (congrFun (sub h.2.1 k.2.1) n) i)
      (congrFun (congrFun (sub h.2.2 k.2.2) n) i))

theorem vec_congr (h : F =ᶠ[𝓝 0] G) : vecCoeff F = vecCoeff G := by
  have he (φ : Vec ℝ → ℝ) : coeff (fun z => φ (F z)) = coeff (fun z => φ (G z)) :=
    congr (h.mono fun _ e => congrArg φ e)
  unfold vecCoeff
  rw [he Prod.fst, he (fun v => v.2.1), he (fun v => v.2.2)]

def Euler (F : Triple) : Triple :=
  (fun z => scale z.1 (vecD (1,0) F z)) + (fun z => scale z.2 (vecD (0,1) F z))

def spin (a b : ℝ) (F : Triple) : Triple :=
  (fun z => scale (b*z.1) (vecD (0,1) F z)) - (fun z => scale (a*z.2) (vecD (1,0) F z))

lemma smooth_X : smooth (fun z => z.1) := Eventually.of_forall (fun _ => contDiffAt_fst)
lemma smooth_Y : smooth (fun z => z.2) := Eventually.of_forall (fun _ => contDiffAt_snd)
lemma smooth_const (a : ℝ) : smooth (fun _ => a) := Eventually.of_forall (fun _ => contDiffAt_const)

lemma smoothVec.Euler (h : smoothVec F) : smoothVec (Euler F) :=
  ((h.D _).scale smooth_X).plus ((h.D _).scale smooth_Y)

lemma smoothVec.spin (h : smoothVec F) (a b : ℝ) : smoothVec (spin a b F) :=
  ((h.D _).scale ((smooth_const b).prod smooth_X)).minus
    ((h.D _).scale ((smooth_const a).prod smooth_Y))


lemma layer_zero (v : Plane) (f : Plane → ℝ) : layer v 0 f = f := by
  ext
  simp [layer]

lemma layer_const (v : Plane) (n : ℕ) (a : ℝ) :
    layer v (n+1) (fun _ => a) = 0 := by
  have h : (partialD v)^[n+1] (fun _ => a) = 0 := by
    induction n with
    | zero =>
      ext
      simp [partialD]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext
      simp [partialD]
  ext
  simp [layer,h]

theorem constant (a : ℝ) : coeff (fun _ => a) = term 0 0 a := by
  funext n i
  cases i with
  | zero =>
    cases n <;> simp [coeff,term,layer_zero,layer_const]
  | succ i =>
    have h : layer (0,1) (i+1) (fun _ => a) = (fun _ => 0) := layer_const _ _ _
    by_cases hi : i+1 ≤ n
    · simp only [coeff, if_pos hi, h]
      cases n-(i+1) <;> simp [layer_zero,layer_const,term]
    · simp [coeff,hi,term]

theorem X : coeff (fun z => z.1) = term 1 0 1 := by
  funext n i
  cases i with
  | zero =>
    cases n with
    | zero => simp [coeff, term, layer_zero]
    | succ n =>
      have h := deriv_X smooth_X n 0
      have hx : partialD (1,0) (fun z => z.1) = (fun _ => 1) := by
        ext
        simp [partialD, fderiv_fst]
      rw [hx, constant] at h
      cases n with
      | zero => simpa [term] using h.symm
      | succ n =>
        have hne : ((n+1:ℕ):ℝ)+1 ≠ 0 := by positivity
        simp only [term, Nat.cast_zero, sub_zero, if_neg (by simp : ¬(n+1=0 ∧ 0=0))] at h
        simpa [term] using (mul_eq_zero.mp h.symm).resolve_left hne
  | succ i =>
    have hx : partialD (0,1) (fun z => z.1) = (fun _ => 0) := by
      ext
      simp [partialD, fderiv_fst]
    cases n with
    | zero => simp [coeff, term]
    | succ n =>
      have h' := deriv_Y smooth_X n i
      rw [hx, constant] at h'
      have hne : (i:ℝ)+1 ≠ 0 := by positivity
      simp only [term, ite_self] at h'
      simpa [term] using (mul_eq_zero.mp h'.symm).resolve_left hne

theorem Y : coeff (fun z => z.2) = term 1 1 1 := by
  funext n i
  cases i with
  | zero =>
    cases n with
    | zero => simp [coeff, term, layer_zero]
    | succ n =>
      have h := deriv_X smooth_Y n 0
      have hx : partialD (1,0) (fun z => z.2) = (fun _ => 0) := by
        ext
        simp [partialD, fderiv_snd]
      rw [hx, constant] at h
      have hne : (n:ℝ)+1 ≠ 0 := by positivity
      simp only [term, ite_self, Nat.cast_zero, sub_zero] at h
      simpa [term] using (mul_eq_zero.mp h.symm).resolve_left hne
  | succ i =>
    cases n with
    | zero => simp [coeff,term]
    | succ n =>
      have h := deriv_Y smooth_Y n i
      have hy : partialD (0,1) (fun z => z.2) = (fun _ => 1) := by
        ext
        simp [partialD, fderiv_snd]
      rw [hy, constant] at h
      by_cases hi : i=0
      · subst i
        simpa [term] using h.symm
      · have hne : (i:ℝ)+1 ≠ 0 := by positivity
        simp [term,hi] at h
        simpa [term,hi] using h.resolve_left hne

lemma term_action (m j : ℕ) (a : ℝ) (U : Series (Vec ℝ)) (n i : ℕ) :
    conv scale (term m j a) U n i =
      if m ≤ n ∧ j ≤ i then scale a (U (n-m) (i-j)) else 0 := by
  unfold conv
  by_cases h : m ≤ n ∧ j ≤ i
  · rw [if_pos h, sum_eq_single m]
    · rw [sum_eq_single j]
      · simp [term]
      · intro l _ hl
        simp [term, hl, scale]
      · simp [Nat.lt_succ_of_le h.2]
    · intro l _ hl
      simp [term,hl,scale]
    · simp [Nat.lt_succ_of_le h.1]
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro l hl
    simp only [mem_range] at hk hl
    simp [term, show ¬(k=m ∧ l=j) by omega, scale]

lemma coeff_X (a : ℝ) : coeff (fun z => a*z.1) = term 1 0 a := by
  rw [const_mul smooth_X a, X]
  ext
  simp [term]

lemma coeff_Y (a : ℝ) : coeff (fun z => a*z.2) = term 1 1 a := by
  rw [const_mul smooth_Y a, Y]
  ext
  simp [term]

lemma vec_support (F : Triple) {n i : ℕ} (h : n < i) : vecCoeff F n i = 0 := by
  simp [vecCoeff, support _ h]

/-- The contraction with the radial vector field acts by the total degree. -/
theorem vec_radial (h : smoothVec F) : vecCoeff (Euler F) = radial (vecCoeff F) := by
  rw [Euler,vec_add ((h.D _).scale smooth_X) ((h.D _).scale smooth_Y),
    vec_scale smooth_X (h.D _),vec_scale smooth_Y (h.D _),vec_X h,vec_Y h,X,Y]
  funext n i
  simp only [Pi.add_apply, term_action]
  cases n with
  | zero => simp [radial, scale]
  | succ n =>
    cases i with
    | zero => simp [radial, dX, scale]
    | succ i =>
      simp [radial, dX, dY, scale]
      exact ⟨by ring,by ring,by ring⟩

/-- The linear Hamiltonian vector field in the Morse labels, with the same
sign and index convention as the numerator used by the finite recursion. -/
theorem vec_spin {ι : Type*} (h : smoothVec F) (c : Params ℝ ι) :
    vecCoeff (spin c.a c.b F) = jterm c (vecCoeff F) := by
  have hx : smooth (fun z => c.b*z.1) := (smooth_const c.b).prod smooth_X
  have hy : smooth (fun z => c.a*z.2) := (smooth_const c.a).prod smooth_Y
  rw [spin, vec_sub ((h.D _).scale hx) ((h.D _).scale hy),
    vec_scale hx (h.D _), vec_scale hy (h.D _), vec_X h, vec_Y h,
    coeff_X, coeff_Y]
  funext n i
  simp only [Pi.sub_apply, term_action]
  cases n with
  | zero =>
    cases i with
    | zero => simp [jterm, vec_support F (by decide : 0 < 1), scale]
    | succ i =>
      cases i with
      | zero =>
        simp [jterm, vec_support F (by decide : 0 < 2), scale]
      | succ i =>
        simp [jterm, vec_support F (Nat.succ_pos _), scale]
  | succ n =>
    cases i with
    | zero => simp [jterm, dY, scale]
    | succ i =>
      simp [jterm, dX, dY, scale]
      exact ⟨by ring,by ring,by ring⟩


theorem smoothVec_iff : smoothVec F ↔ ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ F z := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    filter_upwards [ha,hb,hc] with z a b c
    exact a.prodMk (b.prodMk c)
  · intro h
    exact ⟨h.mono (fun _ he => he.fst),h.mono (fun _ he => he.snd.fst),
      h.mono (fun _ he => he.snd.snd)⟩

theorem vecD_eq (h : smoothVec F) (v : Plane) :
    vecD v F =ᶠ[𝓝 0] (fun z => fderiv ℝ F z v) := by
  filter_upwards [smoothVec_iff.mp h] with z hz
  have a := hz.fst.differentiableAt (by simp)
  have b := hz.snd.fst.differentiableAt (by simp)
  have c := hz.snd.snd.differentiableAt (by simp)
  have he := a.hasFDerivAt.prodMk (b.hasFDerivAt.prodMk c.hasFDerivAt)
  exact (congrArg (fun L : Plane →L[ℝ] Vec ℝ => L v) he.fderiv).symm

theorem origin (f : Plane → ℝ) : coeff f 0 0 = f 0 := by
  simp [coeff,layer_zero]

theorem vec_origin (F : Triple) : vecCoeff F 0 0 = F 0 := by
  simp [vecCoeff,origin]

theorem vec_first_X (h : smoothVec F) : vecCoeff F 1 0 = vecD (1,0) F 0 := by
  have he := congrFun (congrFun (vec_X h) 0) 0
  rw [vec_origin] at he
  simpa [dX,scale] using he.symm

theorem vec_first_Y (h : smoothVec F) : vecCoeff F 1 1 = vecD (0,1) F 0 := by
  have he := congrFun (congrFun (vec_Y h) 0) 0
  rw [vec_origin] at he
  simpa [dY,scale] using he.symm

end QSR.Projection.Gauged.Taylor
