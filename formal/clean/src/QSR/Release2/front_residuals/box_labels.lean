import QSR.Release2.front_residuals.common_box
import QSR.Release2.front_residuals.elliptic_tests

/-! Coordinates of the actual box used by both residuals, with the closed seam
and a common compact region for all physical error terms. -/
noncomputable section
namespace QSR.FrontResidual.CommonBox
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.FrontCutoff QSR.FrontBox QSR.FrontVolume
open QSR.FrontCoordinates QSR.FrontInvariant QSR.ProjectedTransport QSR.CircleElimination
open Set Function Filter Metric
open scoped ContDiff Topology
open private pack_continuous from QSR.Release2.front_coupling.volume_cells
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ}
  {F : QSR.TokamakTaylor.Cyl→V} {sign ε cap : ℝ}
variable (G : CommonBox Ω B p ψ y r H F sign ε cap)

theorem label_disk {l s : ℝ} (hl : l∈Icc (-G.b) G.b) (hs : s∈Icc (-G.b) G.b) :
    (s,l)∈closedBall (0:Plane) G.b := by
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  exact ⟨hs,hl⟩

theorem labels (ch : ActualChart Ω B u p ψ y J r H F) (eqs : StrongQS Ω B p ψ u)
    {l s t : ℝ} (hl : l∈Icc (-G.b) G.b) (hs : s∈Icc (-G.b) G.b) (ht : t∈Icc (0:ℝ) 1) :
    let x := ellipticPoint G.D l s t
    x=periodicPosition F H (t,s,l) ∧ x∈G.O ∧ G.R x=sign*s ∧ G.L x=l ∧
      tagPhase G.lam ε G.R G.L x=Real.exp (-G.lam*(sign*s+ε*l^2)) := by
  intro x
  have disk := G.label_disk hl hs
  have sm : G.b<r := by linarith [G.original,G.pos]
  have su (z : V) (iz : z∈Ω) := (smoothAt_of_near eqs.smoothU (subset_closure iz)).of_le
    (show (1:WithTop ℕ∞)≤∞ by simp)
  have sr : ContDiffOn ℝ ∞ (fun w : Plane => H w.1) (ball 0 r) := fun _ hw => (ch.return_smoothAt hw).contDiffWithinAt
  obtain ⟨_,_,germs,_⟩ := QSR.FrontPeriodic.normalized_flow_extension ch.patch su ch.smooth sr ch.returns
  have closed : periodicPosition F H (t,s,l)=normalized F H (t,s,l) :=
    (germs _ ⟨ht,closedBall_subset_ball sm disk⟩).1.self_of_nhds
  have key : unpack.symm (l,s,t) ∈ ClosedCell G.b := by
    change unpack (unpack.symm (l,s,t)) ∈ Icc (-G.b) G.b ×ˢ (Icc (-G.b) G.b ×ˢ Icc 0 1)
    rw [unpack.apply_symm_apply]
    exact ⟨hl,hs,ht⟩
  have pt : x=periodicPosition F H (t,s,l) := by
    change G.D.X (unpack.symm (l,s,t))=_
    rw [(G.germ _ key).self_of_nhds,comp_apply,coordOrder_unpack,unpack.apply_symm_apply]
    exact closed.symm
  obtain ⟨ix,rx,lx⟩ := G.positions (t,s,l) ⟨ht,disk⟩
  rw [pt]
  refine ⟨rfl,ix,rx,lx,?_⟩
  change Real.exp (-G.lam*(G.R _+ε*(G.L _*G.L _)))=_
  rw [rx,lx,pow_two]

def compactImage := G.D.X '' ClosedCell G.b

theorem compact_image : IsCompact G.compactImage := by
  have cell : ClosedCell G.b=unpack.symm '' (Icc (-G.b) G.b ×ˢ (Icc (-G.b) G.b ×ˢ Icc (0:ℝ) 1)) := by
    ext x
    change unpack x∈Icc (-G.b) G.b ×ˢ (Icc (-G.b) G.b ×ˢ Icc 0 1) ↔ _
    exact ⟨fun h => ⟨unpack x,h,unpack.symm_apply_apply x⟩,fun ⟨v,h,e⟩ => e ▸ (unpack.apply_symm_apply v).symm ▸ h⟩
  exact (cell.symm ▸ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image pack_continuous).image G.D.continuous

theorem mem_compact_image {l s t : ℝ} (hl : l∈Icc (-G.b) G.b) (hs : s∈Icc (-G.b) G.b) (ht : t∈Icc (0:ℝ) 1) :
    ellipticPoint G.D l s t∈G.compactImage := by
  refine ⟨unpack.symm (l,s,t),?_,rfl⟩
  change unpack (unpack.symm (l,s,t))∈Icc (-G.b) G.b ×ˢ (Icc (-G.b) G.b ×ˢ Icc 0 1)
  rw [unpack.apply_symm_apply]
  exact ⟨hl,hs,ht⟩

#print axioms labels
#print axioms compact_image
end QSR.FrontResidual.CommonBox
