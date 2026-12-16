import Moving

/-! The oriented Frenet frame from the original magnetic field. The axis path
is the one attached to the A1 physical mark. -/
noncomputable section
namespace QSR.Integration.Moving
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology
open private resolve from Physical

def coord (T N H : V) : V →L[ℝ] Vec ℝ := (dotCLM T).prod ((dotCLM N).prod (dotCLM H))

theorem coord_apply (T N H v : V) : coord T N H v = (T ⬝ᵥ v,N ⬝ᵥ v,H ⬝ᵥ v) := rfl

private def linearCoord : (V × V × V) →L[ℝ] (V →L[ℝ] Vec ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => coord t.1 t.2.1 t.2.2
    map_add' := by
      intro x y
      ext v <;> simp [coord_apply,add_dotProduct]
    map_smul' := by
      intro r x
      ext v <;> simp [coord_apply,smul_dotProduct]
  }

private theorem triple (a b : V) : a ×₃ (b ×₃ a) = (a ⬝ᵥ a) • b - (a ⬝ᵥ b) • a := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

private theorem oriented {T N H : V}
    (tt : T ⬝ᵥ T = 1) (nn : N ⬝ᵥ N = 1) (tn : T ⬝ᵥ N = 0) (hh : T ×₃ N = H) :
    ∃ A : Axes, A.toMap = coord T N H := by
  have nt := (dotProduct_comm N T).trans tn
  have nh : N ×₃ H = T := by
    rw [← hh,triple,nn,nt,one_smul,zero_smul,sub_zero]
  have ht : H ×₃ T = N := by
    rw [← cross_anticomm T H,← hh,← cross_anticomm N T,map_neg,neg_neg,triple,tt,tn,
      one_smul,zero_smul,sub_zero]
  refine ⟨⟨coord T N H,?_,?_⟩,rfl⟩
  · intro x y
    have eqn := resolve T N H x
    rw [nh,ht,hh,tt,one_smul] at eqn
    have h := congrArg (fun z => z ⬝ᵥ y) eqn
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm x T,dotProduct_comm x N,
      dotProduct_comm x H] at h
    exact h.symm
  · intro x y
    have a := cross_dot_cross N H x y
    have b := cross_dot_cross H T x y
    have c := cross_dot_cross T N x y
    rw [nh] at a
    rw [ht] at b
    rw [hh] at c
    simp only [coord_apply,cross,a,b,c]
    ext <;> ring

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  (m : Mark Ω B Ψ)

def T (s : ℝ) := (√m.h)⁻¹ • B (m.path s)
def g (s : ℝ) := grad (strength B) (m.path s)
def N (s : ℝ) := (cartLength (g m s))⁻¹ • g m s
def H (s : ℝ) := T m s ×₃ N m s

theorem point {s : ℝ} (hs : s ∈ m.interval) :
    m.path s ∈ Ω ∧ grad Ψ (m.path s) = 0 ∧ strength B (m.path s) = m.h ∧
      0 < cartLength (g m s) := by
  obtain ⟨hi,hz,_⟩ := m.arc.points _ hs
  obtain ⟨hp,kp,_⟩ := m.laws.laws _ (subset_closure hi) hz
  refine ⟨hi,hz,hp,?_⟩
  have ne : cartLength (g m s) ≠ 0 := by
    intro e
    apply kp.ne'
    change cartLength (g m s) / _ = 0
    rw [e,zero_div]
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) ne.symm

theorem ortho (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    {s : ℝ} (hs : s ∈ m.interval) :
    T m s ⬝ᵥ T m s = 1 ∧ N m s ⬝ᵥ N m s = 1 ∧ T m s ⬝ᵥ N m s = 0 := by
  obtain ⟨hi,hz,hb,lg⟩ := point m hs
  have hp := m.laws.positive
  have bg : B (m.path s) ⬝ᵥ g m s = 0 :=
    (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq hi hz).1
  have sq : cartLength (g m s)^2 = g m s ⬝ᵥ g m s :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have bb : B (m.path s) ⬝ᵥ B (m.path s) = m.h := hb
  unfold T N
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,bb,bg,← sq,mul_zero]
  refine ⟨?_,?_,trivial⟩ <;> rw [← mul_assoc,← pow_two,inv_pow]
  · rw [Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · rw [inv_mul_cancel₀ (pow_ne_zero 2 lg.ne')]

def Aligned (A : ℝ → Axes) : Prop :=
  ∀ s ∈ m.interval, (A s).toMap = coord (T m s) (N m s) (H m s)

theorem aligned_exists (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ A : ℝ → Axes, Aligned m A := by
  classical
  have axes (s : ℝ) (hs : s ∈ m.interval) : ∃ A : Axes,
      A.toMap = coord (T m s) (N m s) (H m s) := by
    obtain ⟨tt,nn,tn⟩ := ortho m ho he hq hs
    exact oriented tt nn tn rfl
  have z : (0:ℝ) ∈ m.interval := by simpa [Mark.interval] using m.arc.origin
  refine ⟨fun s => if hs : s ∈ m.interval then (axes s hs).choose else (axes 0 z).choose,?_⟩
  intro s hs
  simp only [dif_pos hs]
  exact (axes s hs).choose_spec

variable {s : ℝ} {A : ℝ → Axes}

theorem frame_vectors (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (align : Aligned m A) (hs : s ∈ m.interval) :
    (A s).toMap (T m s) = (1,0,0) ∧ (A s).toMap (N m s) = (0,1,0) ∧
    (A s).toMap (H m s) = (0,0,1) := by
  obtain ⟨tt,nn,tn⟩ := ortho m ho he hq hs
  have at' : (A s).toMap (T m s) = (1,0,0) := by
    rw [align _ hs,coord_apply,tt,dotProduct_comm (N m s),tn,dotProduct_comm (H m s)]
    simp [H]
  have an : (A s).toMap (N m s) = (0,1,0) := by
    rw [align _ hs,coord_apply,nn,tn,dotProduct_comm (H m s)]
    simp [H]
  refine ⟨at',an,?_⟩
  rw [H,← (A s).cross,at',an]
  simp [cross]

theorem tangent_rate (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (hs : s ∈ m.interval) :
    HasDerivAt (T m) (curvature B (m.path s) • N m s) s := by
  obtain ⟨hi,hz,hb,lg⟩ := point m hs
  have db := (smoothAt_of_near he.smoothB (subset_closure hi)).differentiableAt (by simp)
  have v : HasDerivAt m.path ((√m.h)⁻¹ • B (m.path s)) s := (m.unit s hs).velocity
  have d := (db.hasFDerivAt.comp_hasDerivAt s v).const_smul (√m.h)⁻¹
  rw [map_smul,axis_acceleration ho he hq.flux hi hz,smul_smul,← pow_two,inv_pow,
    Real.sq_sqrt m.laws.positive.le,smul_smul] at d
  change HasDerivAt (T m) ((cartLength (g m s) / (2 * strength B (m.path s))) •
    ((cartLength (g m s))⁻¹ • g m s)) s
  rw [smul_smul,hb,show cartLength (g m s) / (2*m.h) * (cartLength (g m s))⁻¹ =
    m.h⁻¹ * (1/2:ℝ) by field_simp [lg.ne',m.laws.positive.ne']; ring]
  exact d

theorem normal_rate (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (hs : s ∈ m.interval) :
    ∃ v : V, HasDerivAt (N m) v s ∧ coord (T m s) (N m s) (H m s) v =
      (-curvature B (m.path s),0,magneticAxisTorsion B (m.path s)) := by
  obtain ⟨hi,_,hb,lg⟩ := point m hs
  let J := fderiv ℝ (grad (strength B)) (m.path s) (B (m.path s))
  have sm := (QSR.VacuumRank.data_smooth (smoothAt_of_near he.smoothB (subset_closure hi))).1
  have dg : DifferentiableAt ℝ (grad (strength B)) (m.path s) :=
    coordGradient.differentiableAt.comp _ ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have vel : HasDerivAt m.path ((√m.h)⁻¹ • B (m.path s)) s := (m.unit s hs).velocity
  have g' : HasDerivAt (g m) ((√m.h)⁻¹ • J) s := by
    have d := dg.hasFDerivAt.comp_hasDerivAt s vel
    rw [map_smul] at d
    exact d
  let a := fun t => (cartLength (g m t))⁻¹
  have sq : cartLength (g m s)^2 = g m s ⬝ᵥ g m s :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have nz : g m s ⬝ᵥ g m s ≠ 0 := sq ▸ pow_ne_zero 2 lg.ne'
  have ad : DifferentiableAt ℝ a s := by
    have dd := dotCLM.hasDerivAt_of_bilinear g' g'
    exact (dd.sqrt nz).differentiableAt.inv lg.ne'
  let v := a s • ((√m.h)⁻¹ • J) + deriv a s • g m s
  have nd : HasDerivAt (N m) v s := ad.hasDerivAt.smul g'
  have k := tangent_rate m ho he hq hs
  have ov := (dotCLM.hasDerivAt_of_bilinear k nd).deriv
  have nv := (dotCLM.hasDerivAt_of_bilinear nd nd).deriv
  change deriv (fun t => T m t ⬝ᵥ N m t) s = T m s ⬝ᵥ v +
      (curvature B (m.path s) • N m s) ⬝ᵥ N m s at ov
  change deriv (fun t => N m t ⬝ᵥ N m t) s = N m s ⬝ᵥ v + v ⬝ᵥ N m s at nv
  have ort : (fun t => T m t ⬝ᵥ N m t) =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [m.isOpen_interval.mem_nhds hs] with t ht using (ortho m ho he hq ht).2.2
  have norm : (fun t => N m t ⬝ᵥ N m t) =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
    filter_upwards [m.isOpen_interval.mem_nhds hs] with t ht using (ortho m ho he hq ht).2.1
  rw [ort.deriv_eq,deriv_const,smul_dotProduct,smul_eq_mul,(ortho m ho he hq hs).2.1,mul_one] at ov
  rw [norm.deriv_eq,deriv_const,dotProduct_comm v] at nv
  have hd : H m s = ((√m.h)⁻¹ * a s) • (B (m.path s) ×₃ g m s) := by
    unfold H T N a
    rw [LinearMap.map_smul₂,map_smul,smul_smul]
  have hg : H m s ⬝ᵥ g m s = 0 := by
    rw [hd,smul_dotProduct,dotProduct_comm _ (g m s),dot_cross_self,smul_zero]
  refine ⟨v,nd,?_⟩
  rw [coord_apply]
  refine Prod.ext (by dsimp; linarith only [ov]) (Prod.ext (by dsimp; linarith only [nv]) ?_)
  change H m s ⬝ᵥ v = magneticAxisTorsion B (m.path s)
  unfold v magneticAxisTorsion
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,hg,smul_zero,add_zero,
    hd,smul_dotProduct,hb]
  change a s * ((√m.h)⁻¹ * (((√m.h)⁻¹ * a s) * ((B (m.path s) ×₃ g m s) ⬝ᵥ J))) =
    ((B (m.path s) ×₃ g m s) ⬝ᵥ J) / (m.h * (g m s ⬝ᵥ g m s))
  unfold a
  rw [← sq]
  have hp := m.laws.positive
  field_simp
  left
  linear_combination -(cartLength (g m s))^2 * Real.sq_sqrt hp.le

theorem frenet_rate (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (align : Aligned m A) (hs : s ∈ m.interval) :
    FrenetAt A s (curvature B (m.path s)) (magneticAxisTorsion B (m.path s)) := by
  let k := curvature B (m.path s)
  let τ := magneticAxisTorsion B (m.path s)
  obtain ⟨tt,nn,_⟩ := frame_vectors m ho he hq align hs
  have td : HasDerivAt (T m) (k • N m s) s := tangent_rate m ho he hq hs
  obtain ⟨v,nd,vc⟩ := normal_rate m ho he hq hs
  let w := T m s ×₃ v + (k • N m s) ×₃ N m s
  have hd : HasDerivAt (H m) w s := crossCLM.hasDerivAt_of_bilinear td nd
  have nv : (A s).toMap v = (-k,0,τ) := (align _ hs) ▸ vc
  have hw : (A s).toMap w = (0,-τ,0) := by
    unfold w
    rw [map_add,← (A s).cross,← (A s).cross,map_smul,nv,tt,nn]
    simp [cross]
  let L := coord (k • N m s) v w
  refine ⟨L,?_,?_⟩
  · have d := linearCoord.hasFDerivAt.comp_hasDerivAt s (td.prodMk (nd.prodMk hd))
    apply d.congr_of_eventuallyEq
    filter_upwards [m.isOpen_interval.mem_nhds hs] with t ht using align _ ht
  · intro x y
    unfold L
    rw [coord_apply,← (A s).dot,← (A s).dot,← (A s).dot,map_smul,nn,nv,hw]
    simp [dot,y,k,τ]

theorem label_components (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (align : Aligned m A) (hs : s ∈ m.interval) :
    let x := m.path s
    let k := curvature B x
    (A s).toMap (label B x 1 0) = (0,1/k,k * magneticAxisShear B x) ∧
    (A s).toMap (label B x 0 1) = (0,0,k) := by
  obtain ⟨_,_,hsq,_⟩ := point m hs
  obtain ⟨_,nn,hh⟩ := frame_vectors m ho he hq align hs
  have len : cartLength (B (m.path s)) = √m.h := congrArg Real.sqrt hsq
  have hh' : (cartLength (B (m.path s)) * cartLength (g m s))⁻¹ •
      (B (m.path s) ×₃ g m s) = H m s := by
    unfold H T N
    rw [len,LinearMap.map_smul₂,map_smul,smul_smul,mul_inv]
  let k := curvature B (m.path s)
  have eqn (a b : ℝ) : label B (m.path s) a b =
      a • (k⁻¹ • N m s + (k*magneticAxisShear B (m.path s)) • H m s) +
      b • (k • H m s) := by
    rw [← hh']
    rfl
  simp [eqn,map_smul,map_add,nn,hh,k,one_div]

end QSR.Integration.Moving

namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {m : Mark Ω B Ψ} {c q K : ℝ} {P C : ℝ → ℝ} {F : Z → V}
  {l : Fin 5 → ℝ} {r : Remaining}

/-- All coefficients and gauges here refer to the actual spatial chart F.
No frame, arclength derivative law, position jet or velocity jet is supplied. -/
structure Moving.SpatialSlice (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar)
    (r : Remaining) (l : Fin 5 → ℝ) (c q : ℝ) (P C : ℝ → ℝ)
    (F : Z → V) (i : m.interval) : Prop where
  center : F (i.val,0) = m.path i.val
  smooth : Moving.Germ F i.val
  atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (i.val,z)
  xCol : col F Physical.X (i.val,0) = label B (m.path i.val) 1 0
  yCol : col F Physical.Y (i.val,0) = label B (m.path i.val) 0 1
  labels : ∀ᶠ z : Plane in 𝓝 0, flux Ψ c q (Ψ m.x) F =ᶠ[𝓝 (i.val,z)] morse m.a m.b
  reps : ∀ᶠ z : Plane in 𝓝 0, p =ᶠ[𝓝[Ω] F (i.val,z)] P ∘ Ψ ∧
    (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F (i.val,z)] C ∘ Ψ ∧
    ContDiffAt ℝ 1 P (Ψ (F (i.val,z))) ∧ ContDiffAt ℝ 1 C (Ψ (F (i.val,z)))
  massJet : Agree 4 (coeff (fun z => M F (i.val,z))) (mass (m.params r) l)
  fluxJet : Agree 4 (coeff (fun z => I B q F (i.val,z))) (fluxI (m.params r) l)
  gauge : Agree 4 (coeff (ray B q F i.val)) (radialTarget (m.params r))

theorem Moving.center_direction (ss : ∀ i, Moving.SpatialSlice m u p r l c q P C F i)
    (i : m.interval) : col F S (i.val,0) = Moving.T m i.val := by
  have df := ((ss i).smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have d : HasDerivAt (fun t => F (t,0)) (col F S (i.val,0)) i.val :=
    df.comp_hasDerivAt i.val ((hasDerivAt_id i.val).prodMk (hasDerivAt_const i.val (0:Plane)))
  have hit : m.path =ᶠ[𝓝 i.val] fun t => F (t,0) := by
    filter_upwards [m.isOpen_interval.mem_nhds i.property] with t ht using (ss ⟨t,ht⟩).center.symm
  exact (d.congr_of_eventuallyEq hit).unique (m.unit i.val i.property).velocity

theorem Moving.slices_of_spatial (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ss : ∀ i, Moving.SpatialSlice m u p r l c q P C F i) :
    ∃ A : ℝ → Axes, ∀ i, Moving.Slice m u p r l c q P C A F i := by
  obtain ⟨A,align⟩ := Moving.aligned_exists m ho he hq
  refine ⟨A,?_⟩
  intro i
  have sl := ss i
  obtain ⟨ex,ey⟩ := Moving.label_components m ho he hq align i.property
  refine ⟨sl.center,sl.smooth,sl.atF,Moving.frenet_rate m ho he hq align i.property,
    ?_,?_,?_,sl.labels,sl.reps,sl.massJet,sl.fluxJet,sl.gauge⟩
  · rw [Moving.center_direction ss]
    exact (Moving.frame_vectors m ho he hq align i.property).1
  · rw [sl.xCol]; exact ex
  · rw [sl.yCol]; exact ey

def Mark.FrameSections (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar) (K c q : ℝ) : Prop :=
  ∃ (P C : ℝ → ℝ) (F : Z → V) (l : Fin 5 → ℝ) (r : Remaining),
    (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t) ∧
    ∀ i, Moving.SpatialSlice m u p (measured r K c q (Ψ m.x) P C) l c q P C F i

theorem Mark.moving_of_frame (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (h : m.FrameSections u p K c q) :
    m.MovingSections u p K c q := by
  obtain ⟨P,C,F,l,r,pm,sp,sc,ss⟩ := h
  obtain ⟨A,slices⟩ := Moving.slices_of_spatial ho he hq ss
  exact ⟨P,C,F,A,l,r,pm,sp,sc,slices⟩

def FrameLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ m : Mark Ω B Ψ, Ready u m ∧ m.FrameSections u p K c q

theorem movingLift_of_frame (h : FrameLift) : MovingLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,ready,slices⟩ := h Ω B p Ψ u ho he hq c q K lam ε ax hit
  exact ⟨m,ready,Mark.moving_of_frame ho he hq slices⟩

theorem measuredLift_of_frame (h : FrameLift) : MeasuredLift :=
  measuredLift_of_moving (movingLift_of_frame h)

#print axioms Moving.aligned_exists
#print axioms Moving.tangent_rate
#print axioms Moving.normal_rate
#print axioms Moving.frenet_rate
#print axioms Moving.label_components
#print axioms Moving.slices_of_spatial
#print axioms measuredLift_of_frame

end QSR.Integration
