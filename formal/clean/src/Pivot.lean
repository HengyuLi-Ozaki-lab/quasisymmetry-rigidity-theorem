import Reduction
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! MARK §§2,4. These are the proposed highest-derivative coefficients
evaluated on the actual arclength curve. Identifying the recursively
constructed residuals with equations having these coefficients is a
separate obligation. The permanent degeneracy calculation does not use
residuals, or assume an ordinary point at the moving mark. -/
noncomputable section
namespace QSR.Integration.Pivot
open QSR.LocalJet QSR.Target QSR.AxisData Set Filter
open scoped Topology

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}
variable (m : Mark Ω B ψ)

def k : ℝ → ℝ := curvature B ∘ m.path
def W : ℝ → ℝ := w B m.a ∘ m.path
def T : ℝ → ℝ := magneticAxisTorsion B ∘ m.path
def g₁ (s : ℝ) := deriv (k m) s / k m s - W m s
def g₂ (s : ℝ) := T m s + m.a/(k m s)^2 - m.lam/2
def P (s : ℝ) := 8*g₁ m s/(m.a*k m s)
def Q (s : ℝ) := -4*(k m s)^2*g₂ m s/m.a
def C (s : ℝ) := -W m s*(k m s)^2/6 * P m s - m.a * Q m s/(k m s)^3
def H (s : ℝ) := -W m s*(k m s)^2/6 * Q m s + m.a * (k m s)^3 * P m s/4
def Δ (s : ℝ) := P m s * H m s - Q m s * C m s
def Ordinary (s : ℝ) := P m s ≠ 0 ∨ Q m s ≠ 0

theorem a_ne : m.a ≠ 0 := left_ne_zero_of_mul (ne_of_gt m.laws.elliptic)

variable {m} (r : Ready u m)
include r

theorem unit (s : ℝ) : UnitLaws B m.h m.a m.b m.lam m.path s :=
  m.unit s (by rw [r.full]; exact mem_univ _)

theorem positive (s : ℝ) : 0 < k m s := (unit r s).positive

theorem determinant (s : ℝ) :
    Δ m s = 16*k m s*((g₁ m s)^2 + (g₂ m s)^2)/m.a := by
  have ha := a_ne m
  have hk := (positive r s).ne'
  unfold Δ C H Q P
  field_simp
  ring

theorem singular_iff (s : ℝ) :
    ¬ Ordinary m s ↔ g₁ m s = 0 ∧ g₂ m s = 0 := by
  have ha := a_ne m
  have hk := (positive r s).ne'
  simp [Ordinary, P, Q, div_eq_zero_iff, ha, hk]

theorem ordinary_iff (s : ℝ) : Ordinary m s ↔ Δ m s ≠ 0 := by
  rw [determinant r, ne_eq, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  have z : (g₁ m s)^2 + (g₂ m s)^2 = 0 ↔ g₁ m s = 0 ∧ g₂ m s = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp
  simp [z, ← singular_iff r, (positive r s).ne', a_ne m]

/- On either chart R gives exactly the omitted third derivative. -/
omit r in
theorem charts {s x y R : ℝ} (h : P m s*x + Q m s*y = R) :
    (P m s ≠ 0 → x = (R - Q m s*y)/P m s) ∧
    (Q m s ≠ 0 → y = (R - P m s*x)/Q m s) := by
  constructor <;> intro nz <;> apply (eq_div_iff nz).mpr <;> linarith

/-- The right sides correspond to DR and H after removing lower orders. -/
theorem solve_fourth {s : ℝ} (ord : Ordinary m s) (R F : ℝ) :
    ∃! xy : ℝ × ℝ, P m s * xy.1 + Q m s * xy.2 = R ∧
      C m s * xy.1 + H m s * xy.2 = F := by
  have nz := (ordinary_iff r s).mp ord
  refine ⟨⟨(R*H m s - Q m s*F)/Δ m s,(P m s*F - R*C m s)/Δ m s⟩,?_,?_⟩
  · dsimp only
    constructor <;> field_simp <;> unfold Δ <;> ring
  · rintro ⟨x,y⟩ ⟨hr,hf⟩
    dsimp only at *
    rw [← hr,← hf]
    apply Prod.ext <;> apply (eq_div_iff nz).mpr <;> unfold Δ <;> ring

theorem analytic_g (s : ℝ) : AnalyticAt ℝ (g₁ m) s ∧ AnalyticAt ℝ (g₂ m) s := by
  have hk : AnalyticAt ℝ (k m) s := (r.analytic s).2.1
  have ht : AnalyticAt ℝ (T m) s := (r.analytic s).2.2.1
  have hw : AnalyticAt ℝ (W m) s := (r.analytic s).2.2.2.1
  have hn := (positive r s).ne'
  exact ⟨(hk.deriv.div hk hn).sub hw,
    (ht.add (analyticAt_const.div (hk.pow 2) (pow_ne_zero 2 hn))).sub analyticAt_const⟩

/-- An accumulation of simultaneous degeneracies forces both identities
globally on the original analytic arclength curve. -/
theorem permanent {s : ℝ} (acc : ∃ᶠ t in 𝓝[≠] s, ¬ Ordinary m t) :
    ∀ t, ¬ Ordinary m t := by
  have a : AnalyticOnNhd ℝ (g₁ m) univ := fun x _ => (analytic_g r x).1
  have b : AnalyticOnNhd ℝ (g₂ m) univ := fun x _ => (analytic_g r x).2
  have z : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ := fun _ _ => analyticAt_const
  have f := acc.mono fun t h => (singular_iff r t).mp h
  have ga := a.eq_of_frequently_eq z (z₀ := s) (f.mono fun _ h => h.1)
  have gb := b.eq_of_frequently_eq z (z₀ := s) (f.mono fun _ h => h.2)
  intro t
  rw [singular_iff r,ga,gb]
  exact ⟨rfl,rfl⟩

theorem finite_singular (ord : ∃ s, Ordinary m s) {K : Set ℝ} (hc : IsCompact K) :
    {t ∈ K | ¬ Ordinary m t}.Finite := by
  obtain ⟨s,hs⟩ := ord
  by_contra inf
  obtain ⟨t,_,acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf hc
    (fun _ h => h.1)
  have f : ∃ᶠ y in 𝓝[≠] t, y ∈ {t ∈ K | ¬ Ordinary m t} := frequently_mem_iff_neBot.mpr acc
  exact permanent r (f.mono fun _ h => h.2) s hs

theorem forced {s : ℝ} (deg : ¬ Ordinary m s) :
    deriv (k m) s = W m s * k m s ∧ T m s = m.lam/2 - m.a/(k m s)^2 := by
  obtain ⟨h,g⟩ := (singular_iff r s).mp deg
  exact ⟨(div_eq_iff (positive r s).ne').mp (sub_eq_zero.mp h),
    eq_sub_of_add_eq (sub_eq_zero.mp g)⟩

/-- The Pinney equation in original units, with no time rescaling. -/
theorem pinney (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) :
    HasDerivAt (deriv (k m)) (m.a^2/(k m s)^3 - m.a*m.b*k m s) s := by
  have hk : DifferentiableAt ℝ (k m) s := (r.analytic s).2.1.differentiableAt
  have hw : HasDerivAt (W m) (rhs m.a m.b m.lam (k m s) (W m s) (T m s)) s :=
    (unit r s).riccati
  have dk : deriv (k m) = fun t => W m t*k m t := funext fun t => (forced r (deg t)).1
  rw [dk]
  convert hw.mul hk.hasDerivAt using 1
  rw [(forced r (deg s)).2,dk]
  have hn := (positive r s).ne'
  dsimp only [rhs]
  field_simp
  ring

/-- Constant curvature and constant torsion cannot occur together at this mark.
The actual closed embedded parametrization is supplied by the flux axiom. -/
theorem no_helix (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hk : ∀ s, k m s = k m 0) (ht : ∀ s, T m s = T m 0) : False := by
  obtain ⟨γ,curve,hin,crit,_⟩ := hq.flux.axis
  have hz t := (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  have hd := axis_param_normal_definite hq.flux curve hin hz
  have ratio (t : ℝ) : curveTorsion γ t / curveCurvature γ t = T m 0 / k m 0 := by
    obtain ⟨ck,ct⟩ := frenet ho he hq curve hin crit t
    rw [ck,ct]
    have hmem : γ t ∈ {y ∈ closure Ω | grad ψ y = 0} :=
      ⟨subset_closure (hin (mem_range_self t)),hz t⟩
    rw [m.arc.cover] at hmem
    obtain ⟨v,_,hv⟩ := hmem
    have hp : m.path (√m.h*v) = γ t := by
      simp [Mark.path,unitCurve,← mul_assoc,(Real.sqrt_pos.mpr m.laws.positive).ne',hv]
    rw [← hp]
    exact congrArg₂ (fun x y : ℝ => x/y) (ht _) (hk _)
  have hzero := (strongQS_axis_constant_ratio_planar ho he hq curve hin crit hd ratio).1
  have hT : T m 0 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (positive r 0).ne'
  apply m.rate
  constructor
  · change deriv (fun t => k m t ^ 2) 0 = 0
    have eq : (fun t => k m t ^ 2) = (fun _ : ℝ => k m 0 ^ 2) :=
      funext fun t => congrArg (fun z : ℝ => z^2) (hk t)
    rw [eq,deriv_const]
  · simpa [T,Mark.path,unitCurve,m.arc.mark] using hT

theorem nonconstant (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s) : ∃ s, k m s ≠ k m 0 := by
  by_contra! con
  apply no_helix r ho he hq con
  intro s
  rw [(forced r (deg s)).2,(forced r (deg 0)).2,con s]

variable (m)
def U (s : ℝ) := k m s ^ 2
def V₁ (s : ℝ) := k m s * deriv (k m) s
def energy (s : ℝ) := (deriv (k m) s)^2 + m.a*m.b*(k m s)^2 + m.a^2/(k m s)^2
variable {m}

theorem conserved (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) : energy m s = energy m 0 := by
  have h (t : ℝ) : HasDerivAt (energy m) 0 t := by
    have hk : DifferentiableAt ℝ (k m) t := (r.analytic t).2.1.differentiableAt
    have hd := hk.hasDerivAt.pow 2
    have h0 := (positive r t).ne'
    convert (((pinney r deg t).pow 2).add (hd.const_mul (m.a*m.b))).add
      ((hasDerivAt_const t (m.a^2)).div hd (pow_ne_zero 2 h0)) using 1
    norm_num
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s 0

theorem conic (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) :
    V₁ m s ^ 2 = energy m 0 * U m s - m.a*m.b*(U m s)^2 - m.a^2 := by
  rw [← conserved r deg s]
  unfold energy V₁ U
  have hn := (positive r s).ne'
  field_simp
  ring

theorem conic_deriv (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) :
    HasDerivAt (U m) (2*V₁ m s) s ∧
    HasDerivAt (V₁ m) (energy m 0 - 2*(m.a*m.b)*U m s) s := by
  have hk : DifferentiableAt ℝ (k m) s := (r.analytic s).2.1.differentiableAt
  constructor
  · convert hk.hasDerivAt.pow 2 using 1
    norm_num [V₁]
    ring
  · rw [← conserved r deg s]
    convert hk.hasDerivAt.mul (pinney r deg s) using 1
    have hn := (positive r s).ne'
    unfold energy U
    field_simp
    ring

theorem regular_conic (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s) :
    0 < energy m 0 ∧ 4*(m.a*m.b)*m.a^2 < energy m 0 ^ 2 := by
  have ab := m.laws.elliptic
  have hd : Differentiable ℝ (k m) := fun t => (r.analytic t).2.1.differentiableAt
  have hm : ∃ s, deriv (k m) s ≠ 0 := by
    by_contra! z
    obtain ⟨s,hs⟩ := nonconstant r ho he hq deg
    exact hs (is_const_of_deriv_eq_zero hd z s 0)
  obtain ⟨s,hs⟩ := hm
  constructor
  · have := positive r 0
    unfold energy
    positivity
  · have hv : V₁ m s ≠ 0 := mul_ne_zero (positive r s).ne' hs
    have h : 0 < (energy m 0 - 2*(m.a*m.b)*U m s)^2 + 4*(m.a*m.b)*(V₁ m s)^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sq_pos_of_ne_zero hv))
    rw [conic r deg s] at h
    linarith only [h]

omit r
section PolynomialComparison
open Polynomial

/-- A periodic proof of the even/odd coefficient test. In particular there is
no need to postulate that the two signs of velocity occur at each level. -/
theorem separate_coefficients {x v : ℝ → ℝ} {L : ℝ} (hp : 0 < L)
    (period : Function.Periodic x L) (dx : ∀ s, HasDerivAt x (2*v s) s)
    (moves : ∃ s, x s ≠ x 0) {A D : ℝ[X]}
    (rel : ∀ s, A.eval (x s) + v s * D.eval (x s) = 0) : A = 0 ∧ D = 0 := by
  have c : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  obtain ⟨t,ht⟩ := moves
  have interval : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ range x := by
    rcases lt_or_gt_of_ne ht with h|h
    · exact ⟨x t,x 0,h,Ioo_subset_Icc_self.trans (intermediate_value_univ t 0 c)⟩
    · exact ⟨x 0,x t,h,Ioo_subset_Icc_self.trans (intermediate_value_univ 0 t c)⟩
  obtain ⟨a,b,lt,image⟩ := interval
  let prim (R : ℝ[X]) (y : ℝ) := ∫ z in (0:ℝ)..y, R.eval z
  have dprim (R : ℝ[X]) (y : ℝ) : HasDerivAt (prim R) (R.eval y) y :=
    intervalIntegral.integral_hasDerivAt_right (R.continuous.intervalIntegrable _ _)
      R.continuous.stronglyMeasurable.stronglyMeasurableAtFilter R.continuous.continuousAt
  let F := prim (A*D) ∘ x
  have dF (s : ℝ) : HasDerivAt F (-(2*(A.eval (x s))^2)) s := by
    convert (dprim (A*D) (x s)).comp s (dx s) using 1
    rw [eval_mul]
    linear_combination -2 * A.eval (x s) * rel s
  have neg : Antitone F := antitone_of_hasDerivAt_nonpos dF
    (fun s => neg_nonpos.mpr (by positivity))
  have per : Function.Periodic F L := period.comp _
  have vanish (s : ℝ) : A.eval (x s) = 0 := by
    have h : F =ᶠ[𝓝 s] fun _ => F s := by
      filter_upwards [Ioo_mem_nhds (show s-L < s by linarith) (show s < s+L by linarith)] with z hz
      have hl : F s = F (s-L) := by simpa using per (s-L)
      exact ((neg hz.1.le).trans hl.ge).antisymm ((per s).ge.trans (neg hz.2.le))
    have h0 := (dF s).unique ((hasDerivAt_const s (F s)).congr_of_eventuallyEq h)
    nlinarith
  constructor
  · apply A.eq_zero_of_infinite_isRoot
    apply (Ioo_infinite lt).mono
    intro y hy
    obtain ⟨s,rfl⟩ := image hy
    exact vanish s
  · have dG (s : ℝ) : HasDerivAt (prim D ∘ x) 0 s := by
      convert (dprim D (x s)).comp s (dx s) using 1
      have h := rel s
      rw [vanish s,zero_add] at h
      linear_combination -2*h
    have constant := is_const_of_deriv_eq_zero (fun t => (dG t).differentiableAt)
      (fun t => (dG t).deriv)
    apply D.eq_zero_of_infinite_isRoot
    apply (Ioo_infinite lt).mono
    intro y hy
    have h : prim D =ᶠ[𝓝 y] fun _ => prim D (x 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      obtain ⟨s,rfl⟩ := image hz
      exact constant s 0
    exact (dprim D y).unique ((hasDerivAt_const y (prim D (x 0))).congr_of_eventuallyEq h)

end PolynomialComparison
include r

/-! Normalize just the intrinsic curve data. Arclength becomes f*s and the
chosen reflection sends a to a negative number. This does not assert any
Taylor identities for a transformed chart. -/

variable (m)

def f := Real.sqrt (m.a*m.b)
def orient := -|m.a|/m.a
def c := |m.a|/(f m)^3
def M := energy m 0 / (f m)^4
def t₀ := orient m * m.lam / (2*f m)
def X (s : ℝ) := U m (s / f m) / (f m)^2
def Y (s : ℝ) := V₁ m (s / f m) / (f m)^3
def torsion (s : ℝ) := orient m * T m (s / f m) / f m

omit r in
theorem scale_pos : 0 < f m := Real.sqrt_pos.mpr m.laws.elliptic

omit r in
theorem scale_sq : (f m)^2 = m.a*m.b := Real.sq_sqrt m.laws.elliptic.le

omit r in
theorem scale_data : orient m ^ 2 = 1 ∧ orient m * m.a / (f m)^3 = -c m ∧
    orient m * m.b * f m = -1/c m ∧ 0 < c m := by
  have hn := a_ne m
  have ha := abs_pos.mpr hn
  have hf := scale_pos m
  have hab := scale_sq m
  unfold orient c
  refine ⟨?_,?_,?_,by positivity⟩
  · rw [div_pow,neg_sq,sq_abs,div_self (pow_ne_zero 2 hn)]
  · field_simp; ring
  · field_simp
    linear_combination m.b * f m * sq_abs m.a - m.a * f m * hab

variable {m}

theorem normalized_laws (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) :
    0 < X m s ∧
    HasDerivAt (X m) (2*Y m s) s ∧
    HasDerivAt (Y m) (M m - 2*X m s) s ∧
    Y m s ^ 2 = M m * X m s - (X m s)^2 - c m ^ 2 ∧
    torsion m s = t₀ m + c m / X m s := by
  have hf := scale_pos m
  have hk := positive r (s / f m)
  have hn := a_ne m
  have ds := (hasDerivAt_id' s).div_const (f m)
  obtain ⟨dx,dy⟩ := conic_deriv r deg (s / f m)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold X U
    positivity
  · convert (dx.comp s ds).div_const (f m ^ 2) using 1
    unfold Y
    field_simp
    ring_nf; simp
  · convert (dy.comp s ds).div_const (f m ^ 3) using 1
    unfold M X
    rw [← scale_sq m]
    field_simp
    ring
  · unfold M X Y c
    rw [div_pow,div_pow,div_pow,sq_abs,conic r deg,← scale_sq m]
    field_simp
    ring
  · unfold torsion t₀ c X U orient
    rw [(forced r (deg _)).2]
    field_simp
    ring

theorem normalized_regular (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s) : 2*c m < M m := by
  obtain ⟨hp,hq'⟩ := regular_conic r ho he hq deg
  have hf := scale_pos m
  have h : 2 * |m.a| * f m < energy m 0 := by
    by_contra! h
    have gt : (2 * |m.a| * f m)^2 < energy m 0 ^ 2 := by
      rw [mul_pow,mul_pow,sq_abs,scale_sq]
      linarith only [hq']
    exact (not_le.mpr gt) (sq_le_sq' (by linarith) h)
  unfold c M
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h (pow_pos hf 3)]

theorem normalized_independent (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (deg : ∀ s, ¬ Ordinary m s)
    {A D : Polynomial ℝ}
    (rel : ∀ s, A.eval (X m s) + Y m s * D.eval (X m s) = 0) :
    A = 0 ∧ D = 0 := by
  obtain ⟨L,hL,hp⟩ := r.periodic
  have hf := scale_pos m
  have hper : Function.Periodic (X m) (f m * L) := by
    intro s
    unfold X U k
    simp only [add_div,mul_div_cancel_left₀ _ hf.ne',Function.comp_apply,hp (s / f m)]
  refine separate_coefficients (mul_pos hf hL) hper
    (fun s => (normalized_laws r deg s).2.1) ?_ rel
  obtain ⟨s,hs⟩ := nonconstant r ho he hq deg
  refine ⟨f m * s,?_⟩
  unfold X U
  simp only [mul_div_cancel_left₀ _ hf.ne',zero_div]
  intro eq
  have sq := (div_left_inj' (pow_ne_zero 2 hf.ne')).mp eq
  exact hs ((sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right
    (by linarith [positive r s,positive r 0]))

/-- Shear in the reflected, rescaled Frenet convention of MARK §4. -/
theorem normalized_shear (deg : ∀ s, ¬ Ordinary m s) (s : ℝ) :
    (f m)^2 * magneticAxisShear B (m.path (s/f m)) / orient m =
      -Y m s / (c m * X m s) := by
  have hf := scale_pos m
  have hk := positive r (s / f m)
  have hn := a_ne m
  have hp := abs_pos.mpr hn
  unfold X U Y V₁ c orient
  rw [(forced r (deg _)).1]
  unfold W w
  simp only [Function.comp_apply]
  rw [div_div_eq_mul_div]
  field_simp [hp.ne']
  ring

/-- Post-substitution expression of the degree-two residual, in precisely
the normalization and signs printed by pinney_entry.log. The identification
of this expression with the recursively defined residual is not assumed
by earlier lemmas and has not been derived in this module. -/
def reducedR (K p₀ p₁ p₂ M c t u v : ℝ) :=
  -K + 2*M*p₀/c - 2*M/c + M*t/c^2 + p₂*(-M/c^3 + 3*u/c^3) + 6*t -
  3*u*p₀/c + 6*u/c + 2*t^2/c - 3*p₁*v/c^2

theorem entry (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s) {K p₀ p₁ p₂ : ℝ}
    (res : ∀ s, reducedR K p₀ p₁ p₂ (M m) (c m) (t₀ m) (X m s) (Y m s) = 0) :
    p₁ = 0 ∧ p₂ = (c m)^2*(p₀-2) ∧
      K = M m*p₀/c m + M m*t₀ m/(c m)^2 + 2*(t₀ m)^2/c m + 6*t₀ m := by
  let α := -K*(c m)^3 + 2*M m*p₀*(c m)^2 - 2*M m*(c m)^2 +
    M m*t₀ m*c m - p₂*M m + 6*t₀ m*(c m)^3 + 2*(t₀ m)^2*(c m)^2
  let β := 3*p₂ - 3*p₀*(c m)^2 + 6*(c m)^2
  let γ := -3*p₁*c m
  let L := Polynomial.C α + Polynomial.C β * Polynomial.X
  let N := Polynomial.C γ
  have hc := (scale_data m).2.2.2
  have relation (s : ℝ) : L.eval (X m s) + Y m s * N.eval (X m s) = 0 := by
    rw [show L.eval (X m s) + Y m s * N.eval (X m s) =
      (c m)^3 * reducedR K p₀ p₁ p₂ (M m) (c m) (t₀ m) (X m s) (Y m s) from ?_,
      res s,mul_zero]
    simp only [L,N,α,β,γ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,reducedR]
    field_simp
    ring
  obtain ⟨l,n⟩ := normalized_independent r ho he hq deg relation
  have ha : α = 0 := by simpa [L] using congrArg (Polynomial.eval (0:ℝ)) l
  have hb : β = 0 := by simpa [L,ha] using congrArg (Polynomial.eval (1:ℝ)) l
  have hg : γ = 0 := by simpa [N] using congrArg (Polynomial.eval (0:ℝ)) n
  unfold γ at hg
  have h1 : p₁ = 0 := by
    have := (mul_eq_zero.mp hg).resolve_right hc.ne'
    linarith
  unfold β at hb
  have h2 : p₂ = (c m)^2*(p₀-2) := by linarith
  refine ⟨h1,h2,?_⟩
  unfold α at ha
  rw [h2] at ha
  field_simp
  linear_combination -(c m)*ha

/-- The fourth-order F of spatial_pinney_twist.md, with t = t₀. -/
def quartic (M c t : ℝ) :=
  (M^2-4*c^2)*(-3*M*t^4-4*c*t^3-(M+4*c^2)*t^2+c^2) + c^4*(3*M+16*c*t)

/-- Conditional on the two specified fourth-order Laurent coefficients.
In particular division by t is not implicit in eliminating their prefactors. -/
theorem fourth (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s)
    (row₁ : 2*(t₀ m)^2 * quartic (M m) (c m) (t₀ m) / (3*M m*(c m)^3) = 0)
    (row₂ : (M m*(t₀ m)^2-5*(c m)^2) * quartic (M m) (c m) (t₀ m) /
      (6*M m*(c m)^5) = 0) :
    quartic (M m) (c m) (t₀ m) = 0 ∧ m.lam ≠ 0 := by
  have hc := (scale_data m).2.2.2
  have hm := normalized_regular r ho he hq deg
  have mp : 0 < M m := by linarith
  have h₁ := (div_eq_zero_iff.mp row₁).resolve_right (by positivity)
  have h₂ := (div_eq_zero_iff.mp row₂).resolve_right (by positivity)
  have hf : quartic (M m) (c m) (t₀ m) = 0 := by
    by_contra z
    have h := (mul_eq_zero.mp h₁).resolve_right z
    have h' := (mul_eq_zero.mp h₂).resolve_right z
    have ht : (t₀ m)^2 = 0 := by linarith
    rw [ht] at h'
    nlinarith
  refine ⟨hf,?_⟩
  intro h
  have ht : t₀ m = 0 := by simp [t₀,h]
  have pos : 0 < (M m)^2 - 4*(c m)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < M m + 2*c m by positivity)]
  rw [ht] at hf
  norm_num [quartic] at hf
  exact (ne_of_gt (by positivity : 0 < (M m ^ 2 - 4 * c m ^ 2) * c m ^ 2 +
    c m ^ 4 * (3 * M m))) hf

/-- The real parameter box on which the fifth-order resultant would be needed. -/
theorem fifth_box (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (deg : ∀ s, ¬ Ordinary m s) :
    let h := 1 - 4*(c m)^2/(M m)^2
    let x := (c m)^2 / M m
    0 < h ∧ h < 1 ∧ 0 < x ∧ 0 < h + 3*x := by
  have hc := (scale_data m).2.2.2
  have hm := normalized_regular r ho he hq deg
  have mp : 0 < M m := by linarith
  have pos : 0 < 1 - 4*(c m)^2/(M m)^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < M m + 2*c m by positivity)]
  exact ⟨pos,sub_lt_self 1 (by positivity),by positivity,add_pos pos (by positivity)⟩

/-- The permanent-degeneracy alternative on the whole real circuit.
X and Y here denote the normalized scalar functions u,v of MARK §4,
not transverse position coordinates. -/
structure PinneyCase (m : Mark Ω B ψ) : Prop where
  singular : ∀ s, ¬ Ordinary m s
  nonconstant : ∃ s, k m s ≠ k m 0
  pinney : ∀ s, HasDerivAt (deriv (k m)) (m.a^2/(k m s)^3 - m.a*m.b*k m s) s
  signs : 0 < c m ∧ 2*c m < M m
  laws : ∀ s, 0 < X m s ∧
    HasDerivAt (X m) (2*Y m s) s ∧
    HasDerivAt (Y m) (M m - 2*X m s) s ∧
    Y m s ^ 2 = M m * X m s - (X m s)^2 - c m ^ 2 ∧
    torsion m s = t₀ m + c m / X m s
  shear : ∀ s, (f m)^2 * magneticAxisShear B (m.path (s/f m)) / orient m =
      -Y m s / (c m * X m s)
  independent : ∀ A D : Polynomial ℝ,
    (∀ s, A.eval (X m s) + Y m s * D.eval (X m s) = 0) → A = 0 ∧ D = 0

/-- No assumption on any of the six rows is needed for this dichotomy. -/
theorem dichotomy (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ((∃ s, Ordinary m s) ∧ ∀ K : Set ℝ, IsCompact K → {s ∈ K | ¬ Ordinary m s}.Finite) ∨
    PinneyCase m := by
  by_cases h : ∃ s, Ordinary m s
  · exact .inl ⟨h,fun _ => finite_singular r h⟩
  have d : ∀ s, ¬ Ordinary m s := not_exists.mp h
  exact .inr ⟨d,nonconstant r ho he hq d,pinney r d,
    ⟨(scale_data m).2.2.2,normalized_regular r ho he hq d⟩,
    normalized_laws r d,normalized_shear r d,
    fun _ _ => normalized_independent r ho he hq d⟩


theorem analytic_pair (s : ℝ) : AnalyticAt ℝ (P m) s ∧ AnalyticAt ℝ (Q m) s := by
  obtain ⟨h₁,h₂⟩ := analytic_g r s
  have hk : AnalyticAt ℝ (k m) s := (r.analytic s).2.1
  have cst (a : ℝ) : AnalyticAt ℝ (fun _ => a) s := analyticAt_const
  exact ⟨((cst 8).mul h₁).div ((cst m.a).mul hk)
    (mul_ne_zero (a_ne m) (positive r s).ne'),
    (((cst (-4)).mul (hk.pow 2)).mul h₂).div (cst m.a) (a_ne m)⟩

theorem ordinary_open : IsOpen {s | Ordinary m s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s h
  obtain ⟨h₁,h₂⟩ := analytic_pair r s
  rcases h with h|h
  · exact (h₁.continuousAt.eventually_ne h).mono fun _ z => Or.inl z
  · exact (h₂.continuousAt.eventually_ne h).mono fun _ z => Or.inr z

theorem ordinary_punctured (ord : ∃ s, Ordinary m s) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, Ordinary m s := by
  by_contra h
  obtain ⟨s,hs⟩ := ord
  exact permanent r (Filter.not_eventually.mp h) s hs

/-- x,y are the two third derivatives. R is the right side after
moving all lower terms in the first affine equation. Only local
validity of that equation is required to differentiate it. -/
theorem tangent {s : ℝ} {x y R : ℝ → ℝ} {x' y' R' : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hr : HasDerivAt R R' s)
    (eqn : ∀ᶠ z in 𝓝 s, P m z*x z + Q m z*y z = R z) :
    P m s*x' + Q m s*y' = R' - deriv (P m) s*x s - deriv (Q m) s*y s := by
  obtain ⟨h₁,h₂⟩ := analytic_pair r s
  have dr := ((h₁.differentiableAt.hasDerivAt.mul hx).add
    (h₂.differentiableAt.hasDerivAt.mul hy)).unique (hr.congr_of_eventuallyEq eqn)
  linarith only [dr]

end QSR.Integration.Pivot
