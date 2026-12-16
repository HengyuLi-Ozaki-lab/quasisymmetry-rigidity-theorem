import QSR.Release2.front_coupling.slice_crossing
import QSR.Release2.front_coupling.marked_chart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact volume box in exactly the normalized chart supplied by the physical stopping surface. -/
noncomputable section
namespace QSR.FrontBox
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.FrontVolume QSR.FrontMark QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open Metric Set Function Filter
open scoped ContDiff Topology Manifold Matrix

def coordOrder : V ≃L[ℝ] Cyl :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 2,x 1,x 0)
      invFun := fun q => ![q.2.2,q.2.1,q.1]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨t,r,l⟩; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }

theorem coordOrder_unpack (x : V) : coordOrder x=((unpack x).2.2,(unpack x).2.1,(unpack x).1) := by
  obtain ⟨q,rfl⟩ := unpack.symm.surjective x
  rw [unpack.apply_symm_apply,pack_coordinates]
  rfl

/-- A continuous extension agreeing on an open neighborhood suffices for change of
variables. Finite-order smoothness at each point of the closed box provides this neighborhood. -/
private theorem extend {K : Set V} (ck : IsCompact K) {G : V→V}
    (smooth : ∀ x∈K,ContDiffAt ℝ ∞ G x) :
    ∃ Y : V→V, Continuous Y ∧ ∀ x∈K,Y =ᶠ[𝓝 x] G := by
  let O := interior {x | ContinuousAt G x}
  have member (x : V) (hx : x∈K) : x∈O := by
    apply mem_interior_iff_mem_nhds.mpr
    have one := (smooth x hx).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
    filter_upwards [one.eventually (by simp)] with y hy using hy.continuousAt
  have dis : Disjoint Oᶜ K := disjoint_left.mpr fun x h m => h (member x m)
  obtain ⟨χ,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,V)
    (isOpen_interior (s:={x | ContinuousAt G x})).isClosed_compl ck.isClosed dis
  let Y := fun x : V => χ x • G x
  refine ⟨Y,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x∈O
    · exact χ.contMDiff.contDiff.continuous.continuousAt.smul
        (show ContinuousAt G x from interior_subset (s:={y | ContinuousAt G y}) hx)
    · apply (continuousAt_const (y:=(0:V))).congr
      filter_upwards [eventually_nhdsSet_iff_forall.mp h0 x hx] with y hy
      simp [Y,hy]
  · intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp h1 x hx] with y hy
    simp [Y,hy]

private theorem seam_inj {D : Set (ℝ×ℝ)} {X : Cyl→V} (inj : InjOn X (Ico 0 1 ×ˢ D))
    (seam : ∀ w∈D,X (1,w)=X (0,w)) : InjOn X (Ioc 0 1 ×ˢ D) := by
  let wrap := fun t : ℝ => if t=1 then 0 else t
  have mem {t : ℝ} (mt : t∈Ioc 0 1) : wrap t∈Ico 0 1 := by
    by_cases e : t=1
    · simp [wrap,e]
    · simpa [wrap,e] using And.intro mt.1.le (lt_of_le_of_ne mt.2 e)
  have same {t : ℝ} {w : ℝ×ℝ} (m : w∈D) : X (wrap t,w)=X (t,w) := by
    by_cases e : t=1
    · simpa [wrap,e] using (seam w m).symm
    · simp [wrap,e]
  rintro ⟨t,w⟩ ⟨mt,mw⟩ ⟨u,v⟩ ⟨mu,mv⟩ eq
  have h := inj (show (wrap t,w)∈_ from ⟨mem mt,mw⟩) (show (wrap u,v)∈_ from ⟨mem mu,mv⟩)
    ((same mw).trans (eq.trans (same mv).symm))
  have wv : w=v := congrArg Prod.snd h
  refine Prod.ext ?_ wv
  have ht := congrArg Prod.fst h
  change wrap t=wrap u at ht
  dsimp [wrap] at ht
  change t=u
  have tpos := mt.1
  have upos := mu.1
  split_ifs at ht <;> linarith

/-- A physical box with uniform two-sided Jacobian bounds, unchanged angular
orientation, and the original chart on a neighborhood of each point of the closed cell. -/
theorem box_from_normalized {X : Cyl→V} {r : ℝ} (rp : 0<r)
    (smooth : ∀ q∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r, ContDiffAt ℝ ∞ X q)
    (bij : ∀ q∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r, Bijective (fderiv ℝ X q))
    (inj : InjOn X (Ico 0 1 ×ˢ ball (0:ℝ×ℝ) r)) (seam : ∀ w∈ball (0:ℝ×ℝ) r,X (1,w)=X (0,w)) :
    ∃ D : PhysicalBox, D.period=1 ∧ D.l₀= -(r/2) ∧ D.l₁=r/2 ∧ D.r₀= -(r/2) ∧ D.r₁=r/2 ∧
      ∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] X ∘ coordOrder := by
  let I := Icc (-(r/2)) (r/2)
  let K := parameterBox I I (Icc 0 1)
  let cell := parameterBox I I (Ioc 0 1)
  let G := X ∘ coordOrder
  have cs : cell⊆K := fun _ h => ⟨h.1,h.2.1,Ioc_subset_Icc_self h.2.2⟩
  have form : K=coordOrder ⁻¹' (Icc 0 1 ×ˢ (I ×ˢ I)) := by
    ext x
    change ((unpack x).1∈I ∧ (unpack x).2.1∈I ∧ (unpack x).2.2∈Icc 0 1) ↔ _
    rw [mem_preimage,coordOrder_unpack]
    exact ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩
  have ck : IsCompact K := form ▸ coordOrder.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have disk {w : ℝ×ℝ} (hw : w∈I ×ˢ I) : w∈ball (0:ℝ×ℝ) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt]
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hw
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have qmem {x : V} (h : x∈K) : coordOrder x∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r :=
    let h' := form ▸ h
    ⟨h'.1,disk h'.2⟩
  have sm (x : V) (hx : x∈K) : ContDiffAt ℝ ∞ G x := (smooth _ (qmem hx)).comp x coordOrder.contDiff.contDiffAt
  obtain ⟨Y,cy,germ⟩ := extend ck sm
  have jd (x : V) (hx : x∈K) : Bijective (fderiv ℝ G x) := by
    have d := (smooth _ (qmem hx)).differentiableAt (by simp)
    change Bijective (fderiv ℝ (X ∘ coordOrder) x)
    rw [fderiv_comp x d coordOrder.differentiableAt,coordOrder.fderiv]
    exact (bij _ (qmem hx)).comp coordOrder.bijective
  let j := fun x => |(fderiv ℝ G x).det|
  have cj : ContinuousOn j K := fun x hx => (ContinuousLinearMap.continuous_det.continuousAt.comp
    ((sm x hx).fderiv_right (m:=∞) (by simp)).continuousAt).abs.continuousWithinAt
  have jp (x : V) (hx : x∈K) : 0<j x := abs_pos.mpr <|
    isUnit_iff_ne_zero.mp (LinearEquiv.ofBijective (fderiv ℝ G x).toLinearMap (jd x hx)).isUnit_det'
  have kn : K.Nonempty := by
    use coordOrder.symm (0,0,0)
    rw [form,mem_preimage,coordOrder.apply_symm_apply]
    exact ⟨⟨le_rfl,zero_le_one⟩,⟨by dsimp [I]; constructor <;> linarith,by dsimp [I]; constructor <;> linarith⟩⟩
  obtain ⟨a,ha,lo⟩ := ck.exists_isMinOn kn cj
  obtain ⟨b,hb,hi⟩ := ck.exists_isMaxOn kn cj
  have ic {x : V} (hx : x∈cell) : coordOrder x∈Ioc 0 1 ×ˢ ball (0:ℝ×ℝ) r := by
    exact ⟨by rw [coordOrder_unpack]; exact hx.2.2,(qmem (cs hx)).2⟩
  refine ⟨{ l₀ := -(r/2),l₁ := r/2,r₀ := -(r/2),r₁ := r/2,period := 1,period_pos := zero_lt_one,
            X := Y,continuous := cy,DX := fderiv ℝ G,
            diff := fun x hx => (((sm x (cs hx)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
              (germ x (cs hx)), inj := ?_, m := j a,M := j b,lower := jp a ha, upper := (jp b hb).le,
            jac := fun _ hx => ⟨lo (cs hx),hi (cs hx)⟩ },rfl,rfl,rfl,rfl,rfl,germ⟩
  intro x hx y hy h
  apply coordOrder.injective
  apply seam_inj inj seam (ic hx) (ic hy)
  exact (germ x (cs hx)).self_of_nhds.symm.trans (h.trans (germ y (cs hy)).self_of_nhds)

#print axioms box_from_normalized
end QSR.FrontBox
