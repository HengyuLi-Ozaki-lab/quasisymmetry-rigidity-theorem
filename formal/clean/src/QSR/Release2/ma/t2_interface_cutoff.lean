import QSR.Release2.ma.t2_interface_absorption

/-! One common cutoff and a continuous compactly supported residual for the
elliptic-transport inequalities. The residual vanishes on both the inner
plateau of the cutoff and the open region of previously known symmetry. -/
noncomputable section
namespace QSR.TokamakInterfaceWeight
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.TokamakScalarCommutator
open QSR.TokamakHessianEnergy T1SecondOrderNorms MeasureTheory Filter Set Finset
open scoped Topology ContDiff
open private coord_zero coord_cont from QSR.Release2.base.t1_second_order_norms

def cut {ι : Type*} (χ : Scalar) (f : ι → Scalar) (i : ι) (x : V) : ℝ := χ x*f i x

private def excess (Z : Field) (H : ℝ) (f : Fin 3 → Scalar) (v : Option (Fin 3) → Scalar) (x : V) :=
  max 0 (squares (fun i => tokamakLaplacian (f i)) x-H*lower f v x)+
  max 0 (squares (fun i => act Z (v i)) x-H*upper f v x)

private theorem excess_eq_zero {Z : Field} {H : ℝ} {f : Fin 3 → Scalar} {v : Option (Fin 3) → Scalar} {x : V}
    (lap : squares (fun i => tokamakLaplacian (f i)) x≤H*lower f v x)
    (tr : squares (fun i => act Z (v i)) x≤H*upper f v x) : excess Z H f v x=0 := by
  simp [excess, max_eq_left (sub_nonpos.mpr lap),max_eq_left (sub_nonpos.mpr tr)]

private theorem excess_zero (Z : Field) (H : ℝ) (x : V) :
    excess Z H (fun _ => 0) (fun _ => 0) x=0 := by
  have c (j : Fin 3) : coordinateSquare j 0 x=0 := coord_zero (Filter.EventuallyEq.rfl) j
  simp [excess,lower,upper,layers,squares,c,act,tokamakLaplacian]

private theorem coordinate_congr {f g : Scalar} {x : V} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) :
    coordinateSquare j f x=coordinateSquare j g x := by
  have p {f g : Scalar} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
      cartesianPartial i f =ᶠ[𝓝 x] cartesianPartial i g := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with z hz
    simp only [cartesianPartial,hz]
  have d : grad f x=grad g x := by ext i; exact (p h i).self_of_nhds
  have dd (i k : Fin 3) : second i k f x=second i k g x := (p (p h k) i).self_of_nhds
  fin_cases j <;> simp [coordinateSquare,d,dd,h.self_of_nhds]

private theorem excess_congr {Z : Field} {H : ℝ} {f f' : Fin 3 → Scalar}
    {v v' : Option (Fin 3) → Scalar} {x : V} (hf : ∀ i, f i =ᶠ[𝓝 x] f' i)
    (hv : ∀ i, v i =ᶠ[𝓝 x] v' i) : excess Z H f v x=excess Z H f' v' x := by
  have lap (i : Fin 3) : tokamakLaplacian (f i) x=tokamakLaplacian (f' i) x := by
    simp [tokamakLaplacian,((hf i).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)]
  simp only [excess,lower,upper,layers,squares,lap,coordinate_congr (hf _) _,(hv _).self_of_nhds,
    act,(hv _).fderiv_eq (𝕜:=ℝ)]

private theorem family_cut {ι : Type*} {χ : Scalar} {f : ι → Scalar} {O : Set V}
    (sch : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (inO : tsupport χ⊆O)
    (sf : ∀ i x, x∈O → ContDiffAt ℝ ∞ (f i) x) (i : ι) :
    ContDiff ℝ ∞ (cut χ f i) ∧ HasCompactSupport (cut χ f i) ∧ tsupport (cut χ f i)⊆tsupport χ := by
  have off {x : V} (h : x∉tsupport χ) : cut χ f i =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [cut,hy]
  have sub : tsupport (cut χ f i)⊆tsupport χ := by
    intro x hx
    by_contra no
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off no)) hx
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),cc.of_isClosed_subset (isClosed_tsupport _) sub,sub⟩
  by_cases h : x∈tsupport χ
  · exact sch.contDiffAt.mul (sf i x (inO h))
  exact contDiffAt_const.congr_of_eventuallyEq (off h)

structure CutoffSystem (Z : Field) (H : ℝ) (O : Set V) (χ : Scalar)
    (f : Fin 3 → Scalar) (v : Option (Fin 3) → Scalar) (e : Scalar) : Prop where
  field : ∀ i, ContDiff ℝ ∞ (cut χ f i) ∧ HasCompactSupport (cut χ f i) ∧ tsupport (cut χ f i)⊆tsupport χ
  transport : ∀ i, ContDiff ℝ ∞ (cut χ v i) ∧ HasCompactSupport (cut χ v i) ∧ tsupport (cut χ v i)⊆tsupport χ
  continuous : Continuous e
  compact : HasCompactSupport e
  support : tsupport e ⊆ tsupport χ
  nonneg : ∀ x, 0≤e x
  lap : ∀ x, squares (fun i => tokamakLaplacian (cut χ f i)) x≤H*lower (cut χ f) (cut χ v) x+e x
  tr : ∀ x, squares (fun i => act Z (cut χ v i)) x≤H*upper (cut χ f) (cut χ v) x+e x
  plateau : ∀ x∈O, χ =ᶠ[𝓝 x] 1 → e =ᶠ[𝓝 x] 0
  known : ∀ x, (∀ i, f i =ᶠ[𝓝 x] 0) → (∀ i, v i =ᶠ[𝓝 x] 0) → e =ᶠ[𝓝 x] 0

/-- Simultaneous localization of both physical differential inequalities.
The remainder and its support are fixed before choosing a weight parameter. -/
theorem cutoff_system {Z : Field} {H : ℝ} {O : Set V} {χ : Scalar}
    {f : Fin 3 → Scalar} {v : Option (Fin 3) → Scalar} (op : IsOpen O)
    (sf : ∀ i x, x∈O → ContDiffAt ℝ ∞ (f i) x) (sv : ∀ i x, x∈O → ContDiffAt ℝ ∞ (v i) x)
    (sz : ∀ x∈O, ContinuousAt Z x)
    (lap : ∀ x∈O, squares (fun i => tokamakLaplacian (f i)) x≤H*lower f v x)
    (tr : ∀ x∈O, squares (fun i => act Z (v i)) x≤H*upper f v x)
    (sch : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (inO : tsupport χ⊆O) :
    ∃ e : Scalar, CutoffSystem Z H O χ f v e := by
  classical
  let F := cut χ f
  let Vt := cut χ v
  let e := excess Z H F Vt
  have fdata := family_cut sch cc inO sf
  have vdata := family_cut sch cc inO sv
  have off {x : V} (h : x∉tsupport χ) : e x=0 := by
    have germ {ι : Type} (g : ι → Scalar) (i : ι) : cut χ g i =ᶠ[𝓝 x] 0 := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [cut,hy]
    exact (excess_congr (Z:=Z) (H:=H) (germ f) (germ v)).trans (excess_zero Z H x)
  have vanished {x : V} (h : x∉tsupport χ) : e =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds h] with y hy
    exact off hy
  have cutSupport : tsupport e⊆tsupport χ := by
    intro x hx
    by_contra no
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (vanished no)) hx
  have cont : Continuous e := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x∈tsupport χ
    · have layer (j : Fin 3) : Continuous (layers F j) :=
        continuous_finset_sum _ fun i _ => coord_cont (fdata i).1 j
      have mass : Continuous (squares Vt) := continuous_finset_sum _ fun i _ => (vdata i).1.continuous.pow 2
      have ellipt : Continuous (squares (fun i => tokamakLaplacian (F i))) := by
        apply continuous_finset_sum
        intro i _
        apply Continuous.pow
        apply continuous_finset_sum
        intro j _
        exact (((((fdata i).1.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).clm_apply
          contDiff_const).clm_apply contDiff_const).continuous
      have trans : ContinuousAt (squares (fun i => act Z (Vt i))) x := by
        refine tendsto_finset_sum (univ : Finset (Option (Fin 3))) fun i _ => ?_
        have cZ : ContinuousOn Z O := fun y hy => (sz y hy).continuousWithinAt
        have c : ContinuousOn (act Z (Vt i)) O :=
          ((vdata i).1.fderiv_right (m:=∞) (by simp)).continuous.continuousOn.clm_apply cZ
        exact ((c.continuousAt (op.mem_nhds (inO hx))).pow 2)
      have lo : Continuous (lower F Vt) := ((layer 0).add (layer 1)).add mass
      have hi : Continuous (upper F Vt) := (((layer 0).add (layer 1)).add (layer 2)).add mass
      exact (continuousAt_const.max (ellipt.continuousAt.sub (continuousAt_const.mul lo.continuousAt))).add
        (continuousAt_const.max (trans.sub (continuousAt_const.mul hi.continuousAt)))
    exact continuousAt_const.congr (vanished hx).symm
  refine ⟨e,⟨fdata,vdata,cont,cc.of_isClosed_subset (isClosed_tsupport _) cutSupport,cutSupport,?_,?_,?_,?_,?_⟩⟩
  · intro x
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · intro x
    dsimp only [e,excess,F,Vt]
    linarith only [le_max_right 0 (squares (fun i => tokamakLaplacian (cut χ f i)) x-H*lower (cut χ f) (cut χ v) x),
      le_max_left 0 (squares (fun i => act Z (cut χ v i)) x-H*upper (cut χ f) (cut χ v) x)]
  · intro x
    dsimp only [e,excess,F,Vt]
    linarith only [le_max_left 0 (squares (fun i => tokamakLaplacian (cut χ f i)) x-H*lower (cut χ f) (cut χ v) x),
      le_max_right 0 (squares (fun i => act Z (cut χ v i)) x-H*upper (cut χ f) (cut χ v) x)]
  · intro x hx plateau
    filter_upwards [op.mem_nhds hx,plateau.eventually_nhds] with y hy near
    have uncut {ι : Type} (g : ι → Scalar) (i : ι) : cut χ g i =ᶠ[𝓝 y] g i := by
      filter_upwards [near] with z hz
      simp [cut,hz]
    exact (excess_congr (uncut f) (uncut v)).trans (excess_eq_zero (lap y hy) (tr y hy))
  · intro x hf hv
    have zero {ι : Type} [Fintype ι] (g : ι → Scalar) (hg : ∀ i, g i =ᶠ[𝓝 x] 0) :
        ∀ᶠ y in 𝓝 x, ∀ i, cut χ g i =ᶠ[𝓝 y] 0 := by
      apply (Filter.eventually_all).mpr
      intro i
      apply Filter.Eventually.eventually_nhds
      filter_upwards [hg i] with z hz
      simp [cut,hz]
    filter_upwards [zero f hf,zero v hv] with y fy vy
    exact (excess_congr (Z:=Z) (H:=H) fy vy).trans (excess_zero Z H y)

/-- At any point of the topological support of the forcing, the cutoff
has left its unit plateau and at least one physical field has no zero germ. -/
theorem CutoffSystem.active_support {Z : Field} {H : ℝ} {O : Set V} {χ e : Scalar}
    {f : Fin 3 → Scalar} {v : Option (Fin 3) → Scalar}
    (sys : CutoffSystem Z H O χ f v e) (inO : tsupport χ⊆O) {x : V} (h : x∈tsupport e) :
    x∈tsupport χ ∧ ¬(χ =ᶠ[𝓝 x] 1) ∧ ((∃ i, ¬(f i =ᶠ[𝓝 x] 0)) ∨ (∃ i, ¬(v i =ᶠ[𝓝 x] 0))) := by
  classical
  have s := sys.support h
  have nz : ¬(e =ᶠ[𝓝 x] 0) := fun z => (not_mem_tsupport_iff_eventuallyEq.mpr z) h
  refine ⟨s,fun p => nz (sys.plateau x (inO s) p),?_⟩
  by_contra no
  push_neg at no
  exact nz (sys.known x no.1 no.2)

#print axioms cutoff_system
#print axioms CutoffSystem.active_support
end QSR.TokamakInterfaceWeight
