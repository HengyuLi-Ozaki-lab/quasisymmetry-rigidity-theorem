import QSR.Release2.front_coordinates.invariant_periodic
import QSR.Release2.front_coordinates.label_cutoff

/-! Descend a compactly label-supported periodic test to an ambient Cartesian test.
The angular seam belongs to the interior of the resulting physical chart. -/
noncomputable section
namespace QSR.FrontDescent
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontCoordinates
open QSR.FrontInvariant
open Set Filter Function Metric
open scoped Topology ContDiff

def rep (q : Cyl) : Cyl := (toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1,q.2)

private theorem same_period {f : Cyl→ℝ} (p : ∀ w,Periodic (fun t => f (t,w)) 1) (q : Cyl) : f (rep q)=f q := by
  let t : ℝ := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1
  let k := toIcoDiv (p:=(1:ℝ)) zero_lt_one 0 q.1
  have period := (p q.2).zsmul k t
  have sum : t+k • (1:ℝ)=q.1 := toIcoMod_add_toIcoDiv_zsmul .. 
  change f (t+k • (1:ℝ),q.2)=f (t,q.2) at period
  rw [sum] at period
  exact period.symm

/-- Single-valued descent through a local diffeomorphism. The compact physical image
bounds the actual topological support including its boundary. -/
theorem compact_descent {E : Cyl→V} {D : Set (ℝ×ℝ)} (op : IsOpen D) {K : Set (ℝ×ℝ)}
    (ck : IsCompact K) (inside : K⊆D)
    (geom : ∀ q : Cyl,q.2∈D → ContDiffAt ℝ ∞ E q ∧ (fderiv ℝ E q).IsInvertible)
    (wrap : ∀ q,E (rep q)=E q) (injective : InjOn E (Ico 0 1 ×ˢ D))
    {f : Cyl→ℝ} (smooth : ∀ q : Cyl,q.2∈D → ContDiffAt ℝ ∞ f q)
    (period : ∀ w,Periodic (fun t => f (t,w)) 1) (zero : ∀ q : Cyl,q.2∈D → q.2∉K → f q=0) :
    ∃ g : Smooth,g.CS ∧ tsupport g.value⊆E '' (Icc 0 1 ×ˢ K) ∧
      ∀ q : Cyl,q.2∈D → g (E q)=f q := by
  classical
  let A (x : V) := ∃ q : Cyl,q.2∈D ∧ E q=x
  let g := fun x : V => if h : A x then f h.choose else 0
  have same {q q' : Cyl} (m : q.2∈D) (m' : q'.2∈D) (eq : E q=E q') : f q=f q' := by
    have repr {z : Cyl} (hz : z.2∈D) : rep z∈Ico 0 1 ×ˢ D := ⟨toIcoMod_mem_Ico' zero_lt_one _,hz⟩
    have h := injective (repr m) (repr m') ((wrap q).trans (eq.trans (wrap q').symm))
    exact (same_period period q).symm.trans ((congrArg f h).trans (same_period period q'))
  have agree (q : Cyl) (m : q.2∈D) : g (E q)=f q := by
    have a : A (E q) := ⟨q,m,rfl⟩
    rw [show g (E q)=(if h : A (E q) then f h.choose else 0) from rfl,dif_pos a]
    exact same a.choose_spec.1 m a.choose_spec.2
  let S := E '' (Icc 0 1 ×ˢ K)
  have cs : IsCompact S := (isCompact_Icc.prod ck).image_of_continuousOn
    (fun q h => (geom q (inside h.2)).1.continuousAt.continuousWithinAt)
  have off (x : V) (hx : x∉S) : g x=0 := by
    by_cases a : A x
    · obtain ⟨q,m,rfl⟩ := a
      exact (agree q m).trans (zero q m fun h => hx ⟨rep q,⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one _),h⟩,wrap q⟩)
    · simp [g,a]
  have supp : tsupport g⊆S := cs.isClosed.closure_subset_iff.mpr (fun x hx => by
    by_contra outside; exact hx (off x outside))
  refine ⟨⟨g,contDiff_iff_contDiffAt.mpr ?_⟩,cs.of_isClosed_subset (isClosed_tsupport _) supp,supp,agree⟩
  intro x
  by_cases m : x∈S
  · obtain ⟨q,inQ,rfl⟩ := m
    have hq := inside inQ.2
    obtain ⟨sm,⟨L,eqL⟩⟩ := geom q hq
    have d : HasFDerivAt E (L : Cyl→L[ℝ] V) q := eqL ▸ (sm.differentiableAt (by simp)).hasFDerivAt
    have order : (1:WithTop ℕ∞)≤∞ := by simp
    let I := sm.localInverse d order
    have hs : ContDiffAt ℝ ∞ I (E q) := sm.to_localInverse d order
    have hI := sm.hasStrictFDerivAt' d order
    have base : I (E q)=q := hI.localInverse_apply_image
    have ds : ContDiffAt ℝ ∞ (f ∘ I) (E q) := ((base.symm ▸ smooth q hq) : ContDiffAt ℝ ∞ f (I (E q))).comp _ hs
    apply ds.congr_of_eventuallyEq
    have near : ∀ᶠ z in 𝓝 (E q),(I z).2∈D := by
      have con := (continuous_snd.continuousAt.comp hs.continuousAt)
      have hbase : (I (E q)).2∈D := by rw [base]; exact hq
      exact con.eventually (op.mem_nhds hbase)
    filter_upwards [near,hI.eventually_right_inverse] with z hz he
    change E (I z)=z at he
    change g z=f (I z)
    exact (congrArg g he).symm.trans (agree (I z) hz)
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [cs.isClosed.isOpen_compl.mem_nhds m] with z hz using off z hz

#print axioms compact_descent
end QSR.FrontDescent
