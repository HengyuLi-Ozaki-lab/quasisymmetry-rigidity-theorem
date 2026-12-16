import InitialDisk
import QSR.TokamakGlobalTensors

/-! Extend any smooth initial disk germ through a marked axis point along
the genuine generator. The cylinder parameter ranges over the real line. -/
noncomputable section
namespace QSR.Integration.Moving
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix Metric
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F E : Z → V}
  {c q K lam ε : ℝ} {m : Mark Ω B Ψ} {J : Set ℝ} {D : Set Plane}

theorem autonomous {Y : V → V} {f g : ℝ → V}
    (op : IsOpen J) (cv : Convex ℝ J) (zero : 0 ∈ J)
    (sm : ∀ y ∈ Ω, ContDiffAt ℝ 1 Y y)
    (df : ∀ t ∈ J, HasDerivAt f (Y (f t)) t ∧ f t ∈ Ω)
    (dg : ∀ t ∈ J, HasDerivAt g (Y (g t)) t ∧ g t ∈ Ω)
    (eq : f 0 = g 0) : Set.EqOn f g J := by
  let U := {t ∈ J | f t = g t}
  let W := {t ∈ J | f t ≠ g t}
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht,h⟩
    obtain ⟨L,S,nb,lip⟩ := (sm _ (df t ht).2).exists_lipschitzOnWith
    have gf : S ∈ 𝓝 (g t) := h ▸ nb
    have d (k : ℝ → V) (d' : ∀ s ∈ J, HasDerivAt k (Y (k s)) s ∧ k s ∈ Ω)
        (near : S ∈ 𝓝 (k t)) : ∀ᶠ s in 𝓝 t, HasDerivAt k (Y (k s)) s ∧ k s ∈ S := by
      filter_upwards [op.mem_nhds ht,(d' t ht).1.continuousAt near] with s hs ns
      exact ⟨(d' s hs).1,ns⟩
    have e := ODE_solution_unique_of_eventually (v:=fun _ => Y) (s:=fun _ => S)
      (Eventually.of_forall fun _ => lip) (d f df nb) (d g dg gf) h
    exact inter_mem (op.mem_nhds ht) e
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht,h⟩
    have nh := ((df t ht).1.continuousAt.sub (dg t ht).1.continuousAt).eventually_ne
      (sub_ne_zero.mpr h)
    filter_upwards [op.mem_nhds ht,nh] with y hy ne
    exact ⟨hy,sub_ne_zero.mp ne⟩
  have disj : Disjoint U W := Set.disjoint_left.mpr fun _ hu hw => hw.2 hu.2
  have inc : J ⊆ U ∪ W := fun t ht => by
    by_cases h : f t=g t
    · exact Or.inl ⟨ht,h⟩
    exact Or.inr ⟨ht,h⟩
  have sub := cv.isPreconnected.subset_left_of_subset_union ou ow disj inc
    (show (J ∩ U).Nonempty from ⟨0,zero,zero,eq⟩)
  exact fun _ hs => (sub hs).2

theorem complete (patch : GeneratorFlowPatch Ω u J D F)
    (fs : ContDiffOn ℝ ∞ F (J ×ˢ D)) (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y)
    {T : ℝ} (hT : 0 < T) (endT : T ∈ J) (loop : ∀ w ∈ D, F (T,w) = F (0,w)) :
    ∃ E : Z → V, GeneratorFlowPatch Ω u univ D E ∧
      ContDiffOn ℝ ∞ E (univ ×ˢ D) ∧ Set.EqOn E F (J ×ˢ D) := by
  let E := tokamakPeriodicFlow hT F
  obtain ⟨per,smooth,agree⟩ := tokamak_periodic_flow_extension patch fs su hT endT loop
  have ep : ∀ w, Function.Periodic (fun s => E (s,w)) T := per
  let rep := fun w : Z => (toIcoMod hT 0 w.1,w.2)
  have range (w : Z) : (rep w).1 ∈ Icc 0 T :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' hT w.1)
  have inside (w : Z) (hw : w.2 ∈ D) : rep w ∈ J ×ˢ D :=
    ⟨patch.timeConvex.ordConnected.out patch.zeroMem endT (range w),hw⟩
  have pe : GeneratorFlowPatch Ω u univ D E := by
    refine ⟨isOpen_univ,convex_univ,mem_univ _,patch.labelsOpen,
      fun w hw => patch.inside _ (inside w hw.2),?_,?_⟩
    · intro w hw
      exact (smooth.contDiffAt ((isOpen_univ.prod patch.labelsOpen).mem_nhds hw)).of_le
        (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
    · intro w hw
      have da : fderiv ℝ E w = fderiv ℝ F (rep w) :=
        (periodic_phase_representative hT ep w).2.trans
          ((agree (rep w) ⟨range w,hw.2⟩).fderiv_eq (𝕜 := ℝ))
      rw [da]
      exact patch.velocity _ (inside w hw.2)
  refine ⟨E,pe,smooth,?_⟩
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  have d {G : Z → V} {I : Set ℝ} (p : GeneratorFlowPatch Ω u I D G) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun z => G (z,w)) (u (G (t,w))) t ∧ G (t,w) ∈ Ω := by
    refine ⟨?_,p.inside _ ⟨ht,hw⟩⟩
    rw [← p.velocity (t,w) ⟨ht,hw⟩]
    exact ((p.regular (t,w) ⟨ht,hw⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  have eq : E (0,w) = F (0,w) := (agree (0,w) ⟨⟨le_rfl,hT.le⟩,hw⟩).self_of_nhds
  exact autonomous (f:=fun z => E (z,w)) (g:=fun z => F (z,w)) patch.timeOpen
    patch.timeConvex patch.zeroMem su (fun z _ => d pe z (mem_univ _)) (d patch) eq hs

/-- Pull a whole-line flow patch back by arbitrary initial coordinates
in its own time and label variables. -/
theorem reclock (pe : GeneratorFlowPatch Ω u univ D E)
    (se : ContDiffOn ℝ ∞ E (univ ×ˢ D)) {A : Plane → Z}
    (asmooth : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ A w)
    (a0 : (A 0).2 ∈ D) :
    ∃ (G : Z → V) (U : Set Plane), GeneratorFlowPatch Ω u univ U G ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ ∀ w, G (0,w) = E (A w) := by
  let t := ContinuousLinearMap.fst ℝ ℝ Plane
  let l := ContinuousLinearMap.snd ℝ ℝ Plane
  let j := ContinuousLinearMap.inl ℝ ℝ Plane
  let T : Z →L[ℝ] Z := j.comp t
  let arg := fun z : Z => T z + A (l z)
  let G := E ∘ arg
  have near : ∀ᶠ w in 𝓝 (0:Plane), (A w).2 ∈ D :=
    asmooth.self_of_nhds.continuousAt.snd (pe.labelsOpen.mem_nhds a0)
  obtain ⟨U,inside,ou,mu⟩ := _root_.mem_nhds_iff.mp (asmooth.and near)
  have hit (z : Z) (hz : z.2 ∈ U) : arg z ∈ univ ×ˢ D :=
    ⟨mem_univ _,by simpa [arg,T,j,t,l] using (inside hz).2⟩
  have sa (z : Z) (hz : z.2 ∈ U) : ContDiffAt ℝ ∞ arg z :=
    T.contDiff.contDiffAt.add ((inside hz).1.comp z l.contDiff.contDiffAt)
  have atE (z : Z) (hz : z.2 ∈ U) : ContDiffAt ℝ ∞ E (arg z) :=
    se.contDiffAt ((isOpen_univ.prod pe.labelsOpen).mem_nhds (hit z hz))
  have gs (z : Z) (hz : z.2 ∈ U) : ContDiffAt ℝ ∞ G z :=
    (atE z hz).comp z (sa z hz)
  refine ⟨G,U,⟨isOpen_univ,convex_univ,mem_univ _,ou,fun z hz =>
    pe.inside _ (hit z hz.2),?_,?_⟩,mu,
    fun z hz => (gs z hz.2).contDiffWithinAt,?_⟩
  · intro z hz
    exact (gs z hz.2).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  · intro z hz
    have da := ((inside hz.2).1.differentiableAt (by simp)).hasFDerivAt
    have dz := T.hasFDerivAt (x:=z) |>.add (da.comp z l.hasFDerivAt)
    have dg := ((atE z hz.2).differentiableAt (by simp)).hasFDerivAt.comp z dz
    have val := DFunLike.congr_fun dg.fderiv (1,0)
    change fderiv ℝ G z (1,0) =
      fderiv ℝ E (arg z) ((1,0) + fderiv ℝ A z.2 0) at val
    rw [map_zero,add_zero] at val
    exact val.trans (pe.velocity _ (hit z hz.2))
  · intro w
    change E (((0:ℝ),(0:Plane))+A w) = E (A w)
    exact congrArg E (zero_add (A w))

theorem from_plate (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) {x : V} (hx : x ∈ closure Ω) (crit : grad Ψ x = 0)
    (R : Plane → V) (sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w) (orig : R 0 = x) :
    ∃ (G : Z → V) (U : Set Plane), GeneratorFlowPatch Ω u univ U G ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ (fun w => G (0,w)) =ᶠ[𝓝 0] R := by
  obtain ⟨J,r,T,H,F,rp,tp,tj,_,patch,fs,_,axis,seam,inv⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  obtain ⟨s,hs,sx⟩ := axis.subset (show x ∈ {y ∈ closure Ω | grad Ψ y = 0} from ⟨hx,crit⟩)
  change F (s,0) = x at sx
  have su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y := fun _ hy =>
    (smoothAt_of_near hq.smoothU (subset_closure hy)).of_le (by simp)
  obtain ⟨E,pe,se,agree⟩ := complete patch fs su tp tj seam
  have mem : (s,(0:Plane)) ∈ J ×ˢ ball 0 r := ⟨hs,mem_ball_self rp⟩
  obtain ⟨e,eq,src,si⟩ := (inv _ mem).2
  have start : e (s,0) = R 0 := eq ▸ (sx.trans orig.symm)
  have target : R 0 ∈ e.target := start ▸ e.map_source src
  let A := e.symm ∘ R
  have base : A 0 = (s,0) := by
    unfold A
    rw [Function.comp_apply,←start,e.left_inv src]
  rw [sx,←orig] at si
  have ac := si.continuousAt.comp sm.self_of_nhds.continuousAt
  have ma : A 0 ∈ J ×ˢ ball 0 r := base.symm ▸ mem
  have sa : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ A w := by
    filter_upwards [sm,ac ((patch.timeOpen.prod patch.labelsOpen).mem_nhds ma),
      sm.self_of_nhds.continuousAt (e.open_target.mem_nhds target)] with w fw mw tw
    obtain ⟨e',e'F,src',si'⟩ := (inv (A w) mw).2
    have hit : F (A w) = R w := by rw [←eq]; exact e.right_inv tw
    rw [hit] at si'
    have same : (e.symm : V → Z) =ᶠ[𝓝 (R w)] e'.symm := by
      filter_upwards [e.open_target.mem_nhds tw,
        (e.symm.continuousAt tw) (e'.open_source.mem_nhds src')] with v tv vv
      have vi := e'.left_inv vv
      change e'.symm (e' (e.symm v)) = e.symm v at vi
      rw [e'F,←eq,e.right_inv tv] at vi
      exact vi.symm
    exact (si'.congr_of_eventuallyEq same).comp w fw
  obtain ⟨G,U,pg,gu,sg,first⟩ := reclock pe se sa (by rw [base]; exact mem_ball_self rp)
  refine ⟨G,U,pg,gu,sg,?_⟩
  filter_upwards [ac ((patch.timeOpen.prod patch.labelsOpen).mem_nhds ma),
    sm.self_of_nhds.continuousAt (e.open_target.mem_nhds target)] with w mw tw
  rw [first,agree mw,← eq]
  exact e.right_inv tw


/-- A prescribed smooth germ through the marked point has a single moving
extension for all real arclengths with the given center path, speed and clock. -/
theorem extend (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (ready : Ready u m)
    (R : Plane → V) (sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w) (orig : R 0 = m.x) :
    ∃ F : Z → V, (fun z => F (0,z)) =ᶠ[𝓝 0] R ∧
      ∀ s, F (s,0) = m.path s ∧ Germ F s ∧ FlowAt Ω u c q F s := by
  have origMem := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at origMem
  obtain ⟨G,U,patch,gu,sg,first⟩ := from_plate ho he hq (subset_closure origMem.1)
    origMem.2.1 R sm orig
  let F := G ∘ clock c q
  have z : (fun t => F (0,t)) =ᶠ[𝓝 0] R := by
    simpa only [F,Function.comp_apply,clock_apply,mul_zero] using first
  have inU (s : ℝ) : clock c q (s,0) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _,gu⟩
  have reg (s : ℝ) : At Ω u c q F (s,0) :=
    clock_at patch ax.ratio ax.speed (inU s)
  let Y := fun x => (c*q)⁻¹ • u x
  have su : ∀ y ∈ Ω, ContDiffAt ℝ 1 Y y := fun _ hy => contDiffAt_const.smul
    ((smoothAt_of_near hq.smoothU (subset_closure hy)).of_le (by simp))
  have df (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      HasDerivAt (fun t => F (t,0)) (Y (F (s,0))) s ∧ F (s,0) ∈ Ω := by
    refine ⟨?_,(reg s).inside⟩
    rw [show Y (F (s,0)) = _ from (reg s).velocity.symm]
    have ht := ((reg s).smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0:Plane)))
    exact ht
  have dg (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      HasDerivAt m.path (Y (m.path s)) s ∧ m.path s ∈ Ω := by
    have mem : s ∈ m.interval := by simp [Mark.interval,ready.full]
    obtain ⟨ins,crit,_⟩ := point m mem
    obtain ⟨_,uc,_⟩ := ax.data _ (subset_closure ins) crit
    have hq2 := (ax.matches m.laws (subset_closure ins) crit).1
    have sp : (c*q)⁻¹*c = q⁻¹ := by field_simp [ax.ratio,ax.speed.ne']
    have hs : Y (m.path s) = (√m.h)⁻¹ • B (m.path s) := by
      unfold Y
      rw [uc,smul_smul,sp,hq2,Real.sqrt_sq ax.speed.le]
    rw [hs]
    exact ⟨(m.unit s mem).velocity,ins⟩
  have eq : F (0,0) = m.path 0 := by
    have px : m.path 0 = m.x := by simpa [Mark.path,unitCurve] using m.arc.mark
    exact z.self_of_nhds.trans (orig.trans px.symm)
  have center := autonomous (f:=fun t => F (t,0)) (g:=m.path) isOpen_univ convex_univ
    (mem_univ _) su df dg eq
  refine ⟨F,z,fun s => ⟨center (mem_univ s),?_,univ,U,G,patch,gu,mem_univ _,rfl⟩⟩
  have op : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod patch.labelsOpen
  have loc : ∀ᶠ w in 𝓝 ((s,(0:Plane))), clock c q w ∈ ((univ : Set ℝ) ×ˢ U) :=
    (clock c q).continuous.continuousAt (op.mem_nhds (inU s))
  filter_upwards [loc] with w hw
  exact (sg.contDiffAt (op.mem_nhds hw)).comp w (clock c q).contDiff.contDiffAt

end QSR.Integration.Moving
