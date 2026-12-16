import QSR.Release2.front_coupling.phase_convex
import Mathlib.Data.Real.Sqrt

/-! Principal-symbol convexification for the scalar factor arising in A3. -/
noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric Filter
open scoped Topology

/-- The coefficient of the Hessian term in the established Laplace estimate. -/
theorem no_uniform_absorption {c δ : ℝ} (hc : 0<c) (hd : δ≠0) (T : ℝ) :
    ∃ τ>T, 0<τ ∧ τ⁻¹<c*δ^2 := by
  let k := c*δ^2
  have hp : 0<k := mul_pos hc (sq_pos_of_ne_zero hd)
  let τ := max T k⁻¹+1
  have ht : k⁻¹<τ := by dsimp [τ]; linarith [le_max_right T k⁻¹]
  have tp : 0<τ := (inv_pos.mpr hp).trans ht
  exact ⟨τ,by dsimp [τ]; linarith [le_max_left T k⁻¹],tp,
    (inv_lt_comm₀ tp hp).2 ht⟩

abbrev Components := Fin 3 → Smooth
abbrev Coefficients := Fin 3 → Fin 3 → Smooth

def dot (v w : V) : ℝ := ∑ i,v i*w i
def vector (u : Components) (x : V) : V := fun i => u i x
def normal (S : Smooth) (x : V) : V := fun i => D i S x
def rankSize (d : Smooth) (e g : Components) (x : V) :=
  2*|d x| *Real.sqrt (normSq (vector e x))*Real.sqrt (normSq (vector g x))
def rankMatrix (d : Smooth) (e g : Components) : Coefficients := fun i j =>
  cn (if i=j then 1 else 0)+d*(e i*g j+g i*e j)
def action (A : Coefficients) (x v : V) : V := fun i => ∑ j,A i j x*v j
def principal (A : Coefficients) (x v : V) := dot v (action A x v)
def matrixJet (A : Coefficients) (x w u v : V) : ℝ :=
  ∑ k, ∑ i, ∑ j, w k*(D k (A i j) x)*u i*v j

/-- The lambda-independent remainder after normalizing the covector
by tau*lambda*exp(-lambda*S). Matrix derivative terms have their signs. -/
def cost (A : Coefficients) (S : Smooth) (x v : V) : ℝ :=
  let n := normal S x
  let av := action A x v
  let an := action A x n
  form S x av + form S x an + matrixJet A x av v n -
    matrixJet A x an v v/2 + matrixJet A x an n n/2

def normalizedBracket (A : Coefficients) (S : Smooth) (x v : V) (lam : ℝ) : ℝ :=
  lam*((dot (normal S x) (action A x v))^2+(principal A x (normal S x))^2)-cost A S x v

private theorem abs_dot (v w : V) :
    |dot v w| ≤ Real.sqrt (normSq v)*Real.sqrt (normSq w) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun i => |w i|)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [dot,normSq,abs_mul,sq_abs] using h)

theorem rank_quadratic (d : Smooth) (e g : Components) (x v : V) :
    principal (rankMatrix d e g) x v =
      normSq v+2*d x*dot (vector e x) v*dot (vector g x) v := by
  simp [principal,action,rankMatrix,dot,normSq,vector,Fin.sum_univ_three,add_val,mul_val,cn_val]
  ring

theorem rank_lower (d : Smooth) (e g : Components) (x v : V) :
    (1-rankSize d e g x)*normSq v ≤ principal (rankMatrix d e g) x v := by
  rw [rank_quadratic]
  have q := mul_le_mul (abs_dot (vector e x) v) (abs_dot (vector g x) v)
    (abs_nonneg _) (by positivity)
  have a := mul_le_mul_of_nonneg_left q (show 0≤2*|d x| by positivity)
  have sq := Real.sq_sqrt (normSq_pos v)
  have b := neg_abs_le (2*d x*dot (vector e x) v*dot (vector g x) v)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  dsimp [rankSize]
  nlinarith only [a,b,congrArg (fun r : ℝ => 2*|d x| *Real.sqrt (normSq (vector e x))*Real.sqrt (normSq (vector g x))*r) sq]

private def valAt (a : Smooth) (x : V) : ℝ := a x
@[fun_prop] private theorem c_valAt (a : Smooth) : Continuous (valAt a) := a.regular.continuous
@[fun_prop] private theorem c_vector (a : Components) : Continuous (vector a) := continuous_pi fun i => (a i).regular.continuous
@[fun_prop] private theorem c_normal (a : Smooth) : Continuous (normal a) := c_vector (fun i => D i a)
@[fun_prop] private theorem c_normSq : Continuous normSq := by unfold normSq; fun_prop
@[fun_prop] private theorem c_size (d : Smooth) (e g : Components) : Continuous (rankSize d e g) := by
  change Continuous (fun x => 2*|valAt d x| *Real.sqrt (normSq (vector e x))*Real.sqrt (normSq (vector g x)))
  fun_prop
@[fun_prop] private theorem c_principal (A : Coefficients) (v : V→V) (hv : Continuous v) :
    Continuous (fun x => principal A x (v x)) := by
  change Continuous (fun x => ∑ i, v x i*(∑ j,valAt (A i j) x*v x j))
  fun_prop
private theorem c_cost (A : Coefficients) (S : Smooth) :
    Continuous (fun z : V×V => cost A S z.1 z.2) := by
  let a (v : V×V → V) (z : V×V) : V := fun i => ∑ j,valAt (A i j) z.1*v z j
  have ca (v : V×V → V) (hv : Continuous v) : Continuous (a v) := by unfold a; fun_prop
  let n := fun z : V×V => normal S z.1
  have nc : Continuous n := (c_normal S).comp continuous_fst
  let h (v : V×V → V) (z : V×V) := ∑ i,∑ j,valAt (D i (D j S)) z.1*v z i*v z j
  have ch (v : V×V → V) (hv : Continuous v) : Continuous (h v) := by unfold h; fun_prop
  let J (w u v : V×V → V) (z : V×V) :=
    ∑ k,∑ i,∑ j,w z k*valAt (D k (A i j)) z.1*u z i*v z j
  have cj (w u v : V×V → V) (hw : Continuous w) (hu : Continuous u) (hv : Continuous v) :
      Continuous (J w u v) := by unfold J; fun_prop
  let v := fun z : V×V => z.2
  have vc : Continuous v := continuous_snd
  exact (((ch _ (ca _ vc)).add (ch _ (ca _ nc))).add (cj _ _ _ (ca _ vc) vc nc) |>.sub
    ((cj _ _ _ (ca _ nc) vc vc).div_const 2)) |>.add ((cj _ _ _ (ca _ nc) nc nc).div_const 2)

private theorem ball_of_energy {v : V} {c U : ℝ} (cp : 0<c) (bound : c*normSq v≤U) :
    v∈closedBall 0 (Real.sqrt (U/c)) := by
  rw [mem_closedBall_zero_iff]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply Real.le_sqrt_of_sq_le
  simpa [Real.norm_eq_abs,sq_abs] using h.trans ((le_div_iff₀ cp).2 (mul_comm (normSq v) c ▸ bound))

/-- The same entire neighborhood works for all sufficiently large convexification
parameters and all real characteristic covectors. Omitting the imaginary
characteristic equation gives the stronger bound on the whole energy shell. -/
theorem rank_convexification (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (regular : 0<normSq (normal S y)) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ x in 𝓝 y, ∀ lam≥L, ∀ v : V,
      principal (rankMatrix d e g) x v = principal (rankMatrix d e g) x (normal S x) →
      1≤normalizedBracket (rankMatrix d e g) S x v lam := by
  let A := rankMatrix d e g
  let k := (1-rankSize d e g y)/2
  have kp : 0<k := by dsimp [k]; linarith
  let p := fun x => principal A x (normal S x)
  have pc : Continuous p := c_principal _ _ (c_normal _)
  have yp : 0<p y := (mul_pos (sub_pos.mpr small) regular).trans_le (rank_lower d e g y _)
  let m := p y/2
  have mp : 0<m := half_pos yp
  let U := p y+1
  let compact := (isCompact_closedBall y 1).prod (isCompact_closedBall (0:V) (Real.sqrt (U/k)))
  obtain ⟨M,hM⟩ := compact.bddAbove_image (c_cost A S).continuousOn
  let L := (|M|+1)/m^2
  have sqp := sq_pos_of_pos mp
  have lp : 0<L := div_pos (by positivity) sqp
  have sk : ∀ᶠ x in 𝓝 y, rankSize d e g x<1-k :=
    (c_size d e g).continuousAt.eventually_lt continuousAt_const (by dsimp [k]; linarith)
  have low : ∀ᶠ x in 𝓝 y, m<p x := continuousAt_const.eventually_lt pc.continuousAt (by dsimp [m];linarith)
  have up : ∀ᶠ x in 𝓝 y, p x<U := pc.continuousAt.eventually_lt continuousAt_const (by dsimp [U];linarith)
  refine ⟨L,lp,?_⟩
  filter_upwards [sk,low,up,closedBall_mem_nhds y (by norm_num : (0:ℝ)<1)] with x hx hm hu hxball
  intro lam hlam v char
  have hl := rank_lower d e g x v
  have ctrl : k*normSq v≤U := by
    calc k*normSq v ≤ (1-rankSize d e g x)*normSq v := mul_le_mul_of_nonneg_right (by linarith) (normSq_pos _)
         _ ≤ principal A x v := hl
         _ = p x := char
         _ ≤ U := hu.le
  have cap : cost A S x v≤M := hM ⟨(x,v),⟨hxball,ball_of_energy kp ctrl⟩,rfl⟩
  have sq : m^2≤(p x)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hm.le) (add_pos (mp.trans hm) mp).le]
  have lamp := lp.le.trans hlam
  have gain : |M|+1 ≤ lam*(p x)^2 := ((div_le_iff₀ sqp).mp hlam).trans (mul_le_mul_of_nonneg_left sq lamp)
  change 1≤lam*((dot _ _)^2+(p x)^2)-cost A S x v
  nlinarith only [gain,cap,le_abs_self M,mul_nonneg lamp (sq_nonneg (dot (normal S x) (action A x v)))]

/-- Simultaneous convexification for Id and the true rank-two perturbation.
The tag S, lambda, neighborhood and lower bound are shared. -/
theorem common_rank_and_laplace (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (regular : 0<normSq (normal S y)) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ x in 𝓝 y, ∀ lam≥L, ∀ t : Smooth, (t=cn 0 ∨ t=d) → ∀ v : V,
      principal (rankMatrix t e g) x v = principal (rankMatrix t e g) x (normal S x) →
      1≤normalizedBracket (rankMatrix t e g) S x v lam := by
  have zero : rankSize (cn 0) e g y<1 := by simp [rankSize,cn_val]
  obtain ⟨L,lp,hl⟩ := rank_convexification _ _ _ S small regular
  obtain ⟨K,_,hk⟩ := rank_convexification _ _ _ S zero regular
  refine ⟨max L K,lp.trans_le (le_max_left ..),?_⟩
  filter_upwards [hl,hk] with x hx hy
  intro lam hlam t ht
  rcases ht with rfl|rfl
  · exact hy _ ((le_max_right ..).trans hlam)
  · exact hx _ ((le_max_left ..).trans hlam)

#print axioms no_uniform_absorption
#print axioms rank_quadratic
#print axioms rank_lower
#print axioms rank_convexification
#print axioms common_rank_and_laplace
end QSR.ProductPhase
