import Calibration

/-!
Mixed physical derivatives of arbitrary order, and the Frenet conversion
from the real position of the immersion to its arclength velocity.
-/
noncomputable section
namespace QSR.Integration.Moving
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {F G : Z → V} {s : ℝ}

/-- Full chart smoothness on a neighbourhood of one center. -/
def Germ (F : Z → V) (s : ℝ) := ∀ᶠ x in 𝓝 (s,(0:Plane)), ContDiffAt ℝ ∞ F x

theorem Germ.column (h : Germ F s) (d : Z) : Germ (col F d) s := by
  filter_upwards [h] with z hz
  exact (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Germ.mixed (h : Germ F s) (a b : Z) :
    col (col F a) b =ᶠ[𝓝 (s,(0:Plane))] col (col F b) a := by
  filter_upwards [h] with z hz
  have hd := (hz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have da (d : Z) : fderiv ℝ (col F d) z =
      (ContinuousLinearMap.apply ℝ V d).comp (fderiv ℝ (fderiv ℝ F) z) :=
    ((ContinuousLinearMap.apply ℝ V d).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change fderiv ℝ (col F a) z b = fderiv ℝ (col F b) z a
  rw [da,da]
  exact (hz.of_le (m:=2) (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).isSymmSndFDerivAt
    (by norm_num) b a

/-- The coefficient X^(n-i)Y^i in ambient Cartesian coordinates. The recursion
first takes i Y derivatives, then n-i X derivatives, with factorial weights. -/
def raw : ℕ → ℕ → (Z → V) → ℝ → V
  | 0, 0, F, s => F (s,0)
  | 0, _+1, _, _ => 0
  | n+1, 0, F, s => ((n:ℝ)+1)⁻¹ • raw n 0 (col F Physical.X) s
  | n+1, i+1, F, s => ((i:ℝ)+1)⁻¹ • raw n i (col F Physical.Y) s

theorem raw_eq (n i : ℕ) (same : F =ᶠ[𝓝 (s,(0:Plane))] G) : raw n i F s = raw n i G s := by
  induction n generalizing i F G with
  | zero => cases i <;> simp only [raw,same.eq_of_nhds]
  | succ n ih =>
    have eqd (d : Z) : col F d =ᶠ[𝓝 (s,(0:Plane))] col G d := by
      filter_upwards [same.fderiv (𝕜 := ℝ)] with z hz
      simp only [col,hz]
    cases i with
    | zero => rw [raw,raw,ih 0 (eqd Physical.X)]
    | succ i => rw [raw,raw,ih i (eqd Physical.Y)]

theorem raw_derivative (h : Germ F s) (n i : ℕ) :
    HasDerivAt (raw n i F) (raw n i (col F S) s) s := by
  induction n generalizing i F with
  | zero =>
    cases i with
    | zero =>
      have df := (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      exact df.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0:Plane)))
    | succ i => exact hasDerivAt_const s (0:V)
  | succ n ih =>
    cases i with
    | zero =>
      have d := (ih (h.column Physical.X) 0).const_smul ((n:ℝ)+1)⁻¹
      rw [raw_eq n 0 (h.mixed Physical.X S)] at d
      exact d
    | succ i =>
      have d := (ih (h.column Physical.Y) i).const_smul ((i:ℝ)+1)⁻¹
      rw [raw_eq n i (h.mixed Physical.Y S)] at d
      exact d

def read (L : V →L[ℝ] Vec ℝ) (F : Z → V) (s : ℝ) : Triple := fun z => L (F (s,z))

theorem Germ.read_smooth (h : Germ F s) (L : V →L[ℝ] Vec ℝ) :
    smoothVec (read L F s) := by
  apply smoothVec_iff.mpr
  have ds : ContDiff ℝ ∞ (fun z : Plane => (s,z)) := contDiff_const.prodMk contDiff_id
  filter_upwards [ds.continuous.continuousAt.tendsto.eventually (show
    ∀ᶠ y in 𝓝 ((fun z : Plane => (s,z)) 0), ContDiffAt ℝ ∞ F y from h)] with z hz
  exact L.contDiff.contDiffAt.comp _ (hz.comp z ds.contDiffAt)

private theorem read_direction (h : Germ F s) (L : V →L[ℝ] Vec ℝ) (v : Plane) :
    vecD v (read L F s) =ᶠ[𝓝 0] read L (col F (0,v)) s := by
  have ds : ContDiff ℝ ∞ (fun z : Plane => (s,z)) := contDiff_const.prodMk contDiff_id
  filter_upwards [vecD_eq (h.read_smooth L) v,
    ds.continuous.continuousAt.tendsto.eventually (show
    ∀ᶠ y in 𝓝 ((fun z : Plane => (s,z)) 0), ContDiffAt ℝ ∞ F y from h)] with z eq hz
  rw [eq]
  have slice := (hasFDerivAt_const s z (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have df := (hz.differentiableAt (by simp)).hasFDerivAt.comp z slice
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z df).fderiv v

theorem read_coeff (h : Germ F s) (L : V →L[ℝ] Vec ℝ) (n i : ℕ) :
    vecCoeff (read L F s) n i = L (raw n i F s) := by
  induction n generalizing i F with
  | zero =>
    cases i with
    | zero => rw [vec_origin]; rfl
    | succ i => rw [vec_support _ (Nat.succ_pos i),raw,map_zero]
  | succ n ih =>
    cases i with
    | zero =>
      have eqn := congrFun (congrFun ((vec_X (h.read_smooth L)).symm.trans
        (vec_congr (read_direction h L (1,0)))) n) 0
      rw [dX,Nat.cast_zero,sub_zero] at eqn
      change ((n:ℝ)+1) • vecCoeff (read L F s) (n+1) 0 = vecCoeff (read L (col F Physical.X) s) n 0 at eqn
      rw [raw,map_smul,← ih (h.column Physical.X),← eqn,inv_smul_smul₀ (by positivity)]
    | succ i =>
      have eqn := congrFun (congrFun ((vec_Y (h.read_smooth L)).symm.trans
        (vec_congr (read_direction h L (0,1)))) n) i
      change ((i:ℝ)+1) • vecCoeff (read L F s) (n+1) (i+1) =
        vecCoeff (read L (col F Physical.Y) s) n i at eqn
      rw [raw,map_smul,← ih (h.column Physical.Y),← eqn,inv_smul_smul₀ (by positivity)]

theorem disp_coeff (h : Germ F s) (A : Axes) {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    vecCoeff (disp A F s) n i = A.toMap (raw n i F s) := by
  let v := A.toMap (F (s,0))
  have c : smoothVec (fun _ => v) :=
    ⟨smooth_const _,smooth_const _,smooth_const _⟩
  have d : disp A F s = read A.toMap F s - (fun _ => v) := by
    funext z
    simp only [disp,read,map_sub,Pi.sub_apply,v]
  have zero : vecCoeff (fun _ => v) n i = 0 := by
    simp [vecCoeff,Taylor.constant,term,hn]
  rw [d,vec_sub (h.read_smooth _) c,Pi.sub_apply,Pi.sub_apply,zero,sub_zero,read_coeff h]

theorem vel_coeff (h : Germ F s) (A : Axes) (n i : ℕ) :
    vecCoeff (vel A F s) n i = A.toMap (raw n i (col F S) s) :=
  read_coeff (h.column S) A.toMap n i

/-- The frame matrix maps a fixed ambient vector to its three Frenet components.
For a fixed vector its derivative is minus the connection of the moving frame. -/
def FrenetAt (A : ℝ → Axes) (s k τ : ℝ) : Prop :=
  ∃ L : V →L[ℝ] Vec ℝ, HasDerivAt (fun t => (A t).toMap) L s ∧
    ∀ v : V, let w := (A s).toMap v
      L v = (k*w.2.1, -k*w.1+τ*w.2.2, -τ*w.2.1)

variable {A : ℝ → Axes} {k τ : ℝ}

/-- The actual arclength derivative of any nonconstant position coefficient.
The statement works at arbitrary total degree, with out-of-range indices zero. -/
theorem mixed_coefficient (h : Germ F s) (rot : FrenetAt A s k τ)
    {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    let w := vecCoeff (disp (A s) F s) n i
    let v := vecCoeff (vel (A s) F s) n i
    HasDerivAt (fun t => vecCoeff (disp (A t) F t) n i)
      ((k*w.2.1, -k*w.1+τ*w.2.2, -τ*w.2.1) + v) s := by
  obtain ⟨L,hL,law⟩ := rot
  have d := hL.clm_apply (raw_derivative h n i)
  rw [law] at d
  simp only [disp_coeff h _ hn,vel_coeff h]
  apply d.congr_of_eventuallyEq
  have ct : Continuous (fun t : ℝ => (t,(0:Plane))) := continuous_id.prodMk continuous_const
  have loc : ∀ᶠ y in 𝓝 (s,(0:Plane)), ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ F x :=
    eventually_eventually_nhds.mpr h
  filter_upwards [(ct.tendsto s).eventually loc] with t ht using disp_coeff ht _ hn _

private theorem three_rates {f : ℝ → Vec ℝ} {v : Vec ℝ} (h : HasDerivAt f v s) :
    deriv (fun t => (f t).1) s = v.1 ∧
    deriv (fun t => (f t).2.1) s = v.2.1 ∧ deriv (fun t => (f t).2.2) s = v.2.2 := by
  have dh := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h).deriv,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s dh).deriv,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s dh).deriv⟩

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {H : m.interval → Series (Vec ℝ)}

/-- Velocity in the A2 coefficient convention, derived from the true chart.
In degree zero the full velocity is the unit tangent. In positive degrees the
mixed derivative and the change of frame give precisely Gauged.arc. -/
theorem velocity {d : ℕ} (pos : ∀ i : m.interval,
      Agree d (vecCoeff (disp (A i.val) F i.val)) (H i)) (j : m.interval)
    (h : Germ F j.val)
    (rot : FrenetAt A j.val ((m.params r).k j) ((m.params r).τ j))
    (axis : (A j.val).toMap (col F S (j.val,0)) = (1,0,0)) :
    Agree d (vecCoeff (vel (A j.val) F j.val)) (arc (m.params r) H j) := by
  intro n hn i
  by_cases z : n = 0
  · subst n
    by_cases e : i = 0
    · subst i
      rw [vec_origin]
      exact axis
    · rw [vec_support _ (Nat.pos_of_ne_zero e)]
      simp [arc,e]
  · let f := fun t => vecCoeff (disp (A t) F t) n i
    have pe : (fun y => H y n i) = (fun y : m.interval => f y.val) :=
      funext fun y => (pos y n hn i).symm
    have eq (y : m.interval) : H y n i = f y.val := congrFun pe y
    have dx := mixed_coefficient h rot z i
    obtain ⟨ft,fu,fv⟩ := three_rates dx
    simp only [arc,if_neg z,eq]
    change _ = (m.D (fun y => (f y.val).1) j - (m.params r).k j * (f j.val).2.1,
      m.D (fun y => (f y.val).2.1) j + (m.params r).k j * (f j.val).1 -
        (m.params r).τ j * (f j.val).2.2,
      m.D (fun y => (f y.val).2.2) j + (m.params r).τ j * (f j.val).2.1)
    rw [m.D_restrict (fun t => (f t).1),m.D_restrict (fun t => (f t).2.1),
      m.D_restrict (fun t => (f t).2.2)]
    unfold f
    rw [ft,fu,fv]
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

/-- Assembly of an unrestricted degree from actual chart coefficients. The
pure X power of the binormal component is stored separately in Position. -/
def extract {ι : Type*} (P : ι → Triple) (d : ℕ) : Position ℝ ι d where
  t i j := (vecCoeff (P j) d i.val).1
  u i j := (vecCoeff (P j) d i.val).2.1
  h j := (vecCoeff (P j) d 0).2.2
  v i j := (vecCoeff (P j) d (i.val+1)).2.2

theorem extract_spec {ι : Type*} (P : ι → Triple) (d i : ℕ) (j : ι) :
    vecCoeff (P j) d i = posVec (extract P d) j i := by
  by_cases le : i ≤ d
  · cases i with
    | zero => simp [posVec,extract,vCoeff,atY]
    | succ i =>
      simp only [posVec,extract,vCoeff,atY,dif_pos (show i+1 < d+1 by omega),
        dif_pos (show i < d by omega)]
  · rw [vec_support _ (by omega),posVec_out _ _ _ (by omega)]

/-- The only location information required is center and first-order columns.
All higher coefficients are taken from the Taylor expansion on the actual disk. -/
theorem position (m : Mark Ω B Ψ) (r : Remaining) (A : ℝ → Axes) (F : Z → V)
    (j : m.interval) (g : Germ F j.val)
    (ex : (A j.val).toMap (col F Physical.X (j.val,0)) =
      (0,1/(m.params r).k j,(m.params r).k j * (m.params r).S j))
    (ey : (A j.val).toMap (col F Physical.Y (j.val,0)) = (0,0,(m.params r).k j)) :
    let P := fun i : m.interval => disp (A i.val) F i.val
    Agree 4 (vecCoeff (P j))
      (immersion (m.params r) (extract P 2) (extract P 3) (extract P 4) j) := by
  intro P n hn i
  interval_cases n
  · cases i with
    | zero =>
      rw [vec_origin]
      simp [P,disp,immersion,pos]
    | succ i => rw [vec_support _ (Nat.succ_pos i)]; rfl
  · cases i with
    | zero =>
      unfold P
      rw [disp_coeff g _ (by decide : (1:ℕ) ≠ 0)]
      simpa only [raw,Nat.cast_zero,zero_add,inv_one,one_smul] using ex
    | succ i =>
      cases i with
      | zero =>
        unfold P
        rw [disp_coeff g _ (by decide : (1:ℕ) ≠ 0)]
        simpa only [raw,Nat.cast_zero,zero_add,inv_one,one_smul] using ey
      | succ i => rw [vec_support _ (show 1 < i+1+1 by omega)]; rfl
  · exact extract_spec P 2 i j
  · exact extract_spec P 3 i j
  · exact extract_spec P 4 i j

end QSR.Integration.Moving

namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {m : Mark Ω B Ψ} {c q K : ℝ} {P C : ℝ → ℝ} {A : ℝ → Axes} {F : Z → V}
  {l : Fin 5 → ℝ} {r : Remaining}

/-- No second, third or fourth degree position and no velocity series are
specified here. The only frame data are a Frenet family and its three first
columns along the center. Profile, density and radial choices are separate. -/
structure Moving.Slice (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar)
    (r : Remaining) (l : Fin 5 → ℝ) (c q : ℝ) (P C : ℝ → ℝ)
    (A : ℝ → Axes) (F : Z → V) (i : m.interval) : Prop where
  center : F (i.val,0) = m.path i.val
  smooth : Moving.Germ F i.val
  atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (i.val,z)
  frenet : Moving.FrenetAt A i.val ((m.params r).k i) ((m.params r).τ i)
  tangent : (A i.val).toMap (col F S (i.val,0)) = (1,0,0)
  xCol : (A i.val).toMap (col F Physical.X (i.val,0)) =
    (0,1/(m.params r).k i,(m.params r).k i * (m.params r).S i)
  yCol : (A i.val).toMap (col F Physical.Y (i.val,0)) = (0,0,(m.params r).k i)
  labels : ∀ᶠ z : Plane in 𝓝 0, flux Ψ c q (Ψ m.x) F =ᶠ[𝓝 (i.val,z)] morse m.a m.b
  reps : ∀ᶠ z : Plane in 𝓝 0, p =ᶠ[𝓝[Ω] F (i.val,z)] P ∘ Ψ ∧
    (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F (i.val,z)] C ∘ Ψ ∧
    ContDiffAt ℝ 1 P (Ψ (F (i.val,z))) ∧ ContDiffAt ℝ 1 C (Ψ (F (i.val,z)))
  massJet : Agree 4 (coeff (fun z => M F (i.val,z))) (mass (m.params r) l)
  fluxJet : Agree 4 (coeff (fun z => I B q F (i.val,z))) (fluxI (m.params r) l)
  gauge : Agree 4 (coeff (ray B q F i.val)) (radialTarget (m.params r))

theorem Moving.sections (slices : ∀ i, Moving.Slice m u p r l c q P C A F i) :
    ∃ (x : Position ℝ m.interval 2) (y : Position ℝ m.interval 3) (z : Position ℝ m.interval 4),
      ∀ i : m.interval, F (i.val,0) = m.path i.val ∧
        SectionData Ω B u p Ψ (m.params r) l (immersion (m.params r) x y z)
          c q (Ψ m.x) P C i i.val (A i.val) F := by
  let W := fun j : m.interval => disp (A j.val) F j.val
  let H := immersion (m.params r) (Moving.extract W 2) (Moving.extract W 3) (Moving.extract W 4)
  have pos (j : m.interval) : Agree 4 (vecCoeff (W j)) (H j) :=
    Moving.position m r A F j (slices j).smooth (slices j).xCol (slices j).yCol
  refine ⟨Moving.extract W 2,Moving.extract W 3,Moving.extract W 4,?_⟩
  intro i
  have h := slices i
  refine ⟨h.center,?_,h.labels,h.reps,pos i,
    Moving.velocity (m:=m) (r:=r) (H:=H) (A:=A) (F:=F) pos i h.smooth h.frenet h.tangent,
    h.massJet,h.fluxJet,h.gauge⟩
  have t : Tendsto (fun z : Plane => (i.val,z)) (𝓝 0) (𝓝 (i.val,(0:Plane))) :=
    (continuous_const.prodMk continuous_id).tendsto _
  exact h.atF.and (t.eventually h.smooth)

def Mark.MovingSections (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar) (K c q : ℝ) : Prop :=
  ∃ (P C : ℝ → ℝ) (F : Z → V) (A : ℝ → Axes) (l : Fin 5 → ℝ) (r : Remaining),
    (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t) ∧
    ∀ i, Moving.Slice m u p (measured r K c q (Ψ m.x) P C) l c q P C A F i

theorem Mark.measured_of_moving (h : m.MovingSections u p K c q) :
    m.MeasuredSections u p K c q := by
  obtain ⟨P,C,F,A,l,r,pm,sp,sc,slices⟩ := h
  obtain ⟨x,y,z,w⟩ := Moving.sections slices
  exact ⟨P,C,F,fun i => A i.val,l,x,y,z,r,pm,sp,sc,w⟩

def MovingLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ m : Mark Ω B Ψ, Ready u m ∧ m.MovingSections u p K c q

theorem measuredLift_of_moving (h : MovingLift) : MeasuredLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,ready,slices⟩ := h Ω B p Ψ u ho he hq c q K lam ε ax hit
  exact ⟨m,ready,Mark.measured_of_moving slices⟩

#print axioms Moving.raw_derivative
#print axioms Moving.mixed_coefficient
#print axioms Moving.velocity
#print axioms Moving.position
#print axioms Moving.sections
#print axioms measuredLift_of_moving

end QSR.Integration
