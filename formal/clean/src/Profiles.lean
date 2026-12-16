import SmoothRows

/-! # Transverse Taylor coefficients of smooth one-variable flux profiles -/
noncomputable section
namespace QSR.Projection.Gauged.Taylor
open Filter Finset
open scoped Topology ContDiff

def quad (a b : ℝ) (z : Plane) := (b*z.1^2 + a*z.2^2)/2
variable {ι : Type*} {a b : ℝ} {f g : ℝ → ℝ}

abbrev SmoothProfile (L : ℝ → ℝ) : Prop := ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ L t

lemma SmoothProfile.D (h : SmoothProfile f) : SmoothProfile (deriv f) := by
  filter_upwards [h] with z hz
  exact (hz.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma smooth_quad (a b : ℝ) : smooth (quad a b) := by
  apply Eventually.of_forall
  intro z
  unfold quad
  fun_prop (disch := norm_num)

lemma zero_quad (a b : ℝ) : quad a b 0 = 0 := by simp [quad]

lemma SmoothProfile.lift (h : SmoothProfile f) (a b : ℝ) : smooth (f ∘ quad a b) := by
  have ht : Tendsto (quad a b) (𝓝 0) (𝓝 0) := by
    simpa only [zero_quad] using (smooth_quad a b).self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually h, smooth_quad a b] with z hf hq
  exact hf.comp z hq

private lemma chain (h : SmoothProfile f) (a b : ℝ) (v : Plane) :
    partialD v (f ∘ quad a b) =ᶠ[𝓝 0]
      partialD v (quad a b) * (deriv f ∘ quad a b) := by
  have ht : Tendsto (quad a b) (𝓝 0) (𝓝 0) := by
    simpa only [zero_quad] using (smooth_quad a b).self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually h, smooth_quad a b] with z hf hq
  have hd := (hf.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
    (hq.differentiableAt (by simp)).hasFDerivAt
  simp [partialD, hd.fderiv, mul_comm]

private theorem term_mul (m j r l : ℕ) (x y : ℝ) :
    conv (· * ·) (term m j x) (term r l y) = term (m+r) (j+l) (x*y) := by
  funext n i
  unfold conv
  by_cases h : m ≤ n ∧ j ≤ i
  · rw [sum_eq_single m]
    · rw [sum_eq_single j]
      · simp [term, show n-m=r ↔ n=m+r by omega, show i-j=l ↔ i=j+l by omega]
      · intro k _ hk
        simp [term,hk]
      · simp [Nat.lt_succ_of_le h.2]
    · intro k _ hk
      simp [term,hk]
    · simp [Nat.lt_succ_of_le h.1]
  · rw [show term (m+r) (j+l) (x*y) n i = 0 by
          simp [term,show ¬(n=m+r ∧ i=j+l) by omega]]
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro p hp
    simp only [mem_range] at hk hp
    simp [term,show ¬(k=m ∧ p=j) by omega]

theorem quad_coeff (a b : ℝ) :
    coeff (quad a b) = term 2 0 (b/2) + term 2 2 (a/2) := by
  let x : Plane → ℝ := Prod.fst
  let y : Plane → ℝ := Prod.snd
  have hx : smooth x := smooth_X
  have hy : smooth y := smooth_Y
  have u : smooth (fun z => (b/2)*(x*x) z) := (smooth_const _).prod (hx.prod hx)
  have w : smooth (fun z => (a/2)*(y*y) z) := (smooth_const _).prod (hy.prod hy)
  have e : quad a b = (fun z => (b/2)*(x*x) z) + (fun z => (a/2)*(y*y) z) := by
    ext z
    simp [quad,x,y]
    ring
  rw [e, add u w, const_mul (hx.prod hx), const_mul (hy.prod hy), mul hx hx, mul hy hy,
    show coeff x = term 1 0 1 from X, show coeff y = term 1 1 1 from Y,
    term_mul, term_mul]
  ext
  simp [term]

private lemma dcontact (hf : SmoothProfile f) (hg : SmoothProfile g) {d : ℕ}
    (h : ∀ n, n < d → ∀ i, coeff (deriv f ∘ quad a b) n i =
      coeff (deriv g ∘ quad a b) n i)
    (v : Plane) (hv : v = (1,0) ∨ v = (0,1)) :
    Agree d (coeff (partialD v (f ∘ quad a b))) (coeff (partialD v (g ∘ quad a b))) := by
  rw [Taylor.congr (chain hf a b v), Taylor.congr (chain hg a b v),
    mul ((smooth_quad a b).D v) (hf.D.lift a b),
    mul ((smooth_quad a b).D v) (hg.D.lift a b)]
  have h0 (j : ℕ) : coeff (partialD v (quad a b)) 0 j = 0 := by
    rcases hv with rfl | rfl
    · simp [deriv_X (smooth_quad a b),quad_coeff,term]
    · simp [deriv_Y (smooth_quad a b),quad_coeff,term]
  intro n hn i
  apply sum_congr rfl
  intro m hm'
  have := mem_range.mp hm'
  apply sum_congr rfl
  intro j _
  by_cases hm : m = 0
  · simp [hm,h0]
  · simp [h (n-m) (by omega)]

private lemma contact (hf : SmoothProfile f) (hg : SmoothProfile g) {d : ℕ}
    (h0 : f 0 = g 0)
    (h : ∀ n, n < d → ∀ i, coeff (deriv f ∘ quad a b) n i =
      coeff (deriv g ∘ quad a b) n i) :
    Agree (d+1) (coeff (f ∘ quad a b)) (coeff (g ∘ quad a b)) := by
  intro n hn i
  cases n with
  | zero =>
    cases i with
    | zero => simp [origin, zero_quad, h0]
    | succ i => simp [support _ (Nat.succ_pos _)]
  | succ n =>
    cases i with
    | zero =>
      have he := dcontact hf hg h _ (Or.inl rfl) n (by omega) 0
      rw [deriv_X (hf.lift _ _),deriv_X (hg.lift _ _)] at he
      exact mul_left_cancel₀ (by simp; positivity) he
    | succ i =>
      have he := dcontact hf hg h _ (Or.inr rfl) n (by omega) i
      rw [deriv_Y (hf.lift _ _),deriv_Y (hg.lift _ _)] at he
      exact mul_left_cancel₀ (by positivity) he

private lemma contact1 (hf : SmoothProfile f) (hg : SmoothProfile g)
    (h0 : f 0 = g 0) :
    Agree 1 (coeff (f ∘ quad a b)) (coeff (g ∘ quad a b)) :=
  contact hf hg (d:=0) h0 (by intro n hn; omega)

private lemma contact3 (hf : SmoothProfile f) (hg : SmoothProfile g)
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0) :
    Agree 3 (coeff (f ∘ quad a b)) (coeff (g ∘ quad a b)) :=
  contact hf hg (d:=2) h0 (fun n hn => contact1 hf.D hg.D h1 n (by omega))

private lemma first (hf : SmoothProfile f) (a b : ℝ) (u v : ℝ)
    (h0 : f 0 = u) (h1 : deriv f 0 = v) :
    Agree 3 (coeff (f ∘ quad a b))
      (term 0 0 u + (fun n i => v * coeff (quad a b) n i)) := by
  let g : ℝ → ℝ := fun x => u+v*x
  have hg : SmoothProfile g := by
    apply Eventually.of_forall
    intro z
    unfold g
    fun_prop
  have he : deriv g 0 = v := by
    have t := ((hasDerivAt_id' (0:ℝ)).const_mul v).const_add u
    simpa [g] using t.deriv
  apply (contact3 (a:=a) (b:=b) hf hg (by simpa [g]) (h1.trans he.symm)).trans
  have hd : smooth (fun z => v*quad a b z) := (smooth_const _).prod (smooth_quad a b)
  rw [show g ∘ quad a b = (fun _ => u) + (fun z => v*quad a b z) from rfl,
    add (smooth_const _) hd,constant,const_mul (smooth_quad a b)]
  exact Agree.refl _ _

private lemma second (c : Params ℝ ι) (hf : SmoothProfile f)
    (h0 : f 0 = 1) (h1 : deriv f 0 = c₁ c)
    (h2 : deriv (deriv f) 0 = 2*c.C₂) :
    Agree 4 (coeff (f ∘ quad c.a c.b)) (strengthPair c) := by
  let g : ℝ → ℝ := fun x => 1+c₁ c*x+c.C₂*(x*x)
  have hg : SmoothProfile g := by
    apply Eventually.of_forall
    intro z
    unfold g
    fun_prop
  have d : deriv g = fun x => c₁ c + (2*c.C₂)*x := by
    funext x
    have u := hasDerivAt_id' x
    have t := ((u.const_mul (c₁ c)).const_add 1).add ((u.mul u).const_mul c.C₂)
    change deriv (fun x => 1 + c₁ c*x+c.C₂*(x*x)) x = _
    rw [t.deriv]
    ring
  have d0 : deriv g 0 = c₁ c := by simp [d]
  have dd : deriv (deriv g) 0 = 2*c.C₂ := by
    rw [d]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*c.C₂)).const_add (c₁ c)).deriv
  have low := contact3 (a:=c.a) (b:=c.b) hf.D hg.D (h1.trans d0.symm) (h2.trans dd.symm)
  apply (contact (a:=c.a) (b:=c.b) hf hg (d:=3) (by simpa [g])
    (fun n hn => low n (by omega))).trans
  let q := quad c.a c.b
  have hq : smooth q := smooth_quad _ _
  have hq1 : smooth (fun z => c₁ c * q z) := (smooth_const _).prod hq
  have hq2 : smooth (fun z => c.C₂ * (q*q) z) := (smooth_const _).prod (hq.prod hq)
  rw [show g ∘ quad c.a c.b =
      (fun _ => 1) + (fun z => c₁ c * q z) + (fun z => c.C₂ * (q*q) z) from rfl,
    add ((smooth_const _).plus hq1) hq2,add (smooth_const _) hq1,constant,
    const_mul hq,const_mul (hq.prod hq),mul hq hq,
    show coeff q = ψ c from quad_coeff _ _]
  exact Agree.refl _ _

theorem profileC (c : Params ℝ ι) {L : ℝ → ℝ} (h : SmoothProfile L)
    (h0 : L 0 = 1) (h1 : deriv L 0 = c₁ c)
    (h2 : deriv (deriv L) 0 = 2*c.C₂) :
    smooth (L ∘ quad c.a c.b) ∧ Agree 4 (coeff (L ∘ quad c.a c.b)) (strengthPair c) ∧
    smooth (deriv L ∘ quad c.a c.b) ∧
    Agree 3 (coeff (deriv L ∘ quad c.a c.b)) (slopeC c) := by
  refine ⟨h.lift _ _, second c h h0 h1 h2, h.D.lift _ _, ?_⟩
  have hs := first h.D c.a c.b _ _ h1 h2
  rw [show coeff (quad c.a c.b) = ψ c from quad_coeff _ _] at hs
  exact hs

theorem profileP (c : Params ℝ ι) {L : ℝ → ℝ} (h : SmoothProfile L)
    (h1 : deriv L 0 = -c.lam-c₁ c)
    (h2 : deriv (deriv L) 0 = c.n₂-(c₁ c)^2-2*c.C₂) :
    smooth (deriv L ∘ quad c.a c.b) ∧
    Agree 3 (coeff (deriv L ∘ quad c.a c.b)) (slopeP c) := by
  refine ⟨h.D.lift _ _, ?_⟩
  have hs := first h.D c.a c.b _ _ h1 h2
  rw [show coeff (quad c.a c.b) = ψ c from quad_coeff _ _] at hs
  exact hs

end QSR.Projection.Gauged.Taylor
