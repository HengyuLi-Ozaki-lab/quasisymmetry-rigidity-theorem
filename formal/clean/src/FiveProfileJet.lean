import Assembly9

/-! Taylor expansion after the quadratic flux substitution. Matching two
ordinary derivatives gives agreement through transverse degree five. -/
noncomputable section
namespace QSR.Projection.Gauged.Taylor
open Filter Finset
open scoped Topology ContDiff

variable {ι : Type*} {f g : ℝ → ℝ}

private lemma quad_chain (h : SmoothProfile f) (a b : ℝ) (v : Plane) :
    partialD v (f ∘ quad a b) =ᶠ[𝓝 0]
      partialD v (quad a b) * (deriv f ∘ quad a b) := by
  have ht : Tendsto (quad a b) (𝓝 0) (𝓝 0) := by
    simpa only [zero_quad] using (smooth_quad a b).self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually h, smooth_quad a b] with z hf hq
  have hd := (hf.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
    (hq.differentiableAt (by simp)).hasFDerivAt
  simp [partialD, hd.fderiv, mul_comm]

private lemma gain_two (a b : ℝ) (hf : SmoothProfile f) (hg : SmoothProfile g) {d : ℕ}
    (h0 : f 0 = g 0)
    (h : ∀ n, n < d → ∀ i, coeff (deriv f ∘ quad a b) n i =
      coeff (deriv g ∘ quad a b) n i) :
    Agree (d+1) (coeff (f ∘ quad a b)) (coeff (g ∘ quad a b)) := by
  have dc (v : Plane) (hv : v = (1,0) ∨ v = (0,1)) :
      Agree d (coeff (partialD v (f ∘ quad a b))) (coeff (partialD v (g ∘ quad a b))) := by
    rw [Taylor.congr (quad_chain hf a b v), Taylor.congr (quad_chain hg a b v),
      mul ((smooth_quad a b).D v) (hf.D.lift a b),
      mul ((smooth_quad a b).D v) (hg.D.lift a b)]
    have cv (j : ℕ) : coeff (partialD v (quad a b)) 0 j = 0 := by
      rcases hv with rfl | rfl
      · simp [deriv_X (smooth_quad a b),quad_coeff,term]
      · simp [deriv_Y (smooth_quad a b),quad_coeff,term]
    intro n hn i
    apply sum_congr rfl
    intro m hm₀
    have := mem_range.mp hm₀
    apply sum_congr rfl
    intro j _
    by_cases hm : m = 0
    · simp [hm,cv]
    · simp [h (n-m) (by omega)]
  intro n hn i
  cases n with
  | zero =>
    cases i with
    | zero => simp [origin, zero_quad, h0]
    | succ i => simp [support _ (Nat.succ_pos _)]
  | succ n =>
    cases i with
    | zero =>
      have he := dc _ (Or.inl rfl) n (by omega) 0
      rw [deriv_X (hf.lift _ _),deriv_X (hg.lift _ _)] at he
      exact mul_left_cancel₀ (by simp; positivity) he
    | succ i =>
      have he := dc _ (Or.inr rfl) n (by omega) i
      rw [deriv_Y (hf.lift _ _),deriv_Y (hg.lift _ _)] at he
      exact mul_left_cancel₀ (by positivity) he

theorem contact_five (a b : ℝ) (hf : SmoothProfile f) (hg : SmoothProfile g)
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0)
    (h2 : deriv (deriv f) 0 = deriv (deriv g) 0) :
    Agree 5 (coeff (f ∘ quad a b)) (coeff (g ∘ quad a b)) := by
  have e := gain_two a b hf.D.D hg.D.D (d:=0) h2 (by intro n hn; omega)
  have t := gain_two a b hf.D hg.D (d:=2) h1 (fun n hn => e n (by omega))
  exact gain_two a b hf hg (d:=4) h0 (fun n hn => t n (by omega))

def t2 (d : Params ℝ ι) (u v w : ℝ) : Series ℝ :=
  term 0 0 u + (fun n i => v * ψ d n i) +
    (fun n i => w * conv (· * ·) (ψ d) (ψ d) n i)

theorem profile_five (d : Params ℝ ι) (hf : SmoothProfile f) (u v w : ℝ)
    (h0 : f 0 = u) (h1 : deriv f 0 = v) (h2 : deriv (deriv f) 0 = 2*w) :
    Agree 5 (coeff (f ∘ quad d.a d.b)) (t2 d u v w) := by
  let g : ℝ → ℝ := fun x => u + v*x + w*(x*x)
  have hg : SmoothProfile g := by
    apply Eventually.of_forall
    intro z
    unfold g
    fun_prop
  have dg : deriv g = fun x => v + (2*w)*x := by
    funext x
    have e := hasDerivAt_id' x
    have t := ((e.const_mul v).const_add u).add ((e.mul e).const_mul w)
    change deriv (fun x => u + v*x + w*(x*x)) x = _
    rw [t.deriv]
    ring
  have d0 : deriv g 0 = v := by simp [dg]
  have dd : deriv (deriv g) 0 = 2*w := by
    rw [dg]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*w)).const_add v).deriv
  apply (contact_five d.a d.b hf hg (by simpa [g]) (h1.trans d0.symm)
    (h2.trans dd.symm)).trans
  let q := quad d.a d.b
  have hq : smooth q := smooth_quad _ _
  have hq1 : smooth (fun z => v * q z) := (smooth_const _).prod hq
  have hq2 : smooth (fun z => w * (q*q) z) := (smooth_const _).prod (hq.prod hq)
  rw [show g ∘ quad d.a d.b =
      (fun _ => u) + (fun z => v * q z) + (fun z => w * (q*q) z) from rfl,
    add ((smooth_const _).plus hq1) hq2,add (smooth_const _) hq1,constant,
    const_mul hq,const_mul (hq.prod hq),mul hq hq,
    show coeff q = ψ d from quad_coeff _ _]
  exact Agree.refl _ _

def thirdHalf (L : ℝ → ℝ) := deriv (deriv (deriv L)) 0 / 2

theorem slope_five (d : Params ℝ ι) (hf : SmoothProfile f) (u v : ℝ)
    (h1 : deriv f 0 = u) (h2 : deriv (deriv f) 0 = v) :
    Agree 5 (coeff (deriv f ∘ quad d.a d.b)) (t2 d u v (thirdHalf f)) :=
  profile_five d hf.D _ _ _ h1 h2 (by unfold thirdHalf; ring)

end QSR.Projection.Gauged.Taylor
