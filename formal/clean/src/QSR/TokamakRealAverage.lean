import QSR.TokamakRigidTurn
import QSR.TokamakFlowInvariants
import QSR.TokamakReferenceCommute

/-! An actual averaged coordinate map from the circular-axis input, built from
the same clock, chart and conserved tensors. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.TokamakTaylor QSR.Rotation QSR.RotationVariation Set Metric Matrix Function Filter
open scoped Topology ContDiff

/-- A translation of the time coordinate in the averaged chart is an ambient
proper rotation. Its differential transports all three columns together. -/
theorem tokamak_average_columns_rotate {F : Cyl → V} {b o : V} {T t : ℝ} {w : ℝ × ℝ}
    (letA : Cyl → V) (definition : letA = tokamakFlowAverage T (tokamakTurnEquiv b) o F)
    (s0 : DifferentiableAt ℝ letA (0,w)) (st : DifferentiableAt ℝ letA (t,w)) :
    (∀ v : Cyl, fderiv ℝ letA (t,w) v = tokamakTurn b t (fderiv ℝ letA (0,w) v)) ∧
    generatorChartVolume letA (t,w) = generatorChartVolume letA (0,w) := by
  let shift : Cyl → Cyl := fun q => q + (t,0)
  have sh : HasFDerivAt shift (ContinuousLinearMap.id ℝ Cyl) (0,w) :=
    (hasFDerivAt_id ((0:ℝ),w)).add_const (t,0)
  have base : shift (0,w) = (t,w) := by simp [shift]
  have equiv : letA ∘ shift = fun q => o + tokamakTurn b t (letA q-o) := by
    funext q
    rw [definition]
    change o + tokamakTurn b (q.1+t) _ = o + tokamakTurn b t ((o + _)-o)
    rw [add_sub_cancel_left,add_comm q.1 t,tokamakTurn_add]
    rw [show (shift q).2 = q.2 by simp [shift]]
    rfl
  have d := congrArg (fun f : Cyl → V => fderiv ℝ f (0,w)) equiv
  have left : HasFDerivAt (letA ∘ shift) ((fderiv ℝ letA (t,w)).comp (ContinuousLinearMap.id ℝ Cyl)) (0,w) :=
    (show HasFDerivAt letA (fderiv ℝ letA (t,w)) (shift (0,w)) from base ▸ st.hasFDerivAt).comp (0,w) sh
  have right := (((tokamakTurn b t).hasFDerivAt.comp (0,w) (s0.hasFDerivAt.sub_const o)).const_add o)
  dsimp only at d
  have deriv := left.fderiv.symm.trans (d.trans right.fderiv)
  have col (v : Cyl) : fderiv ℝ letA (t,w) v = tokamakTurn b t (fderiv ℝ letA (0,w) v) := DFunLike.congr_fun deriv v
  refine ⟨col,?_⟩
  obtain ⟨metric,orient,_⟩ := tokamakTurn_rigid b t
  unfold generatorChartVolume
  change fderiv ℝ letA (t,w) et ⬝ᵥ
    (fderiv ℝ letA (t,w) ex ×₃ fderiv ℝ letA (t,w) ey) = _
  rw [show fderiv ℝ letA (t,w) et = _ from col et,
    show fderiv ℝ letA (t,w) ex = _ from col ex,
    show fderiv ℝ letA (t,w) ey = _ from col ey]
  exact (congrArg (fun z : V => tokamakTurn b t (fderiv ℝ letA (0,w) et) ⬝ᵥ z)
    (orient _ _).symm).trans (metric _ _)

#print axioms tokamak_average_columns_rotate
/-- Realization of the time average on the full circuit. The period, angular
velocity, parameterization, its inverse germs, and all integrand data are
constructed from the physical fields. -/
theorem strongQS_circle_actual_average {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∃ (I : Set ℝ) (r T H l : ℝ) (F : Cyl → V),
      let D := ball (0 : ℝ × ℝ) r
      let A := tokamakFlowAverage T (tokamakTurnEquiv (l • a)) o F
      0 < r ∧ 0 < T ∧ T ∈ I ∧ 0 < H ∧ l ≠ 0 ∧ Periodic (tokamakTurn (l • a)) T ∧
      GeneratorFlowPatch Ω u I D F ∧ ContDiffOn ℝ ∞ F (I ×ˢ D) ∧ ContDiffOn ℝ ∞ A (I ×ˢ D) ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' I ∧
      (∀ w ∈ D, F (T,w) = F (0,w)) ∧ ContDiffOn ℝ ∞ (generatorChartMagnetic F B) D ∧
      (∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q)) = q.2 ∧
        generatorChartVolume F q = generatorChartVolume F (0,q.2) ∧
        fderiv ℝ F q (generatorChartMagnetic F B q.2) = B (F q) ∧
        ∀ v : Cyl, B (F q) ⬝ᵥ fderiv ℝ F q v = B (F (0,q.2)) ⬝ᵥ fderiv ℝ F (0,q.2) v) ∧
      ∀ t ∈ I, let q : Cyl := (t,0)
        A q = F q ∧ fderiv ℝ A q = fderiv ℝ F q ∧
        ∃ G : V → Cyl, G (A q) = q ∧ ContDiffAt ℝ ∞ G (A q) ∧
          (∀ᶠ z in 𝓝 q, G (A z) = z) ∧ (∀ᶠ y in 𝓝 (A q), A (G y) = y) ∧
          (F ∘ G) (A q) = A q ∧ HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ V) (A q) ∧
          let ref := tokamakFlowReference A G (generatorChartMagnetic F B)
          ContDiffAt ℝ ∞ ref (A q) ∧
          (B ∘ (F ∘ G)) =ᶠ[𝓝 (A q)] (fun y => fderiv ℝ (F ∘ G) y (ref y)) ∧
          variation (K (l • a) o) ref =ᶠ[𝓝 (A q)] 0 := by
  obtain ⟨I,r,T,H,F,hr,hT,it,hH,patch,fs,axis,loop,bs,actual⟩ :=
    strongQS_axis_flow_tensor_invariants ho he hq
  have d0 := Metric.mem_ball_self (x := (0 : ℝ × ℝ)) hr
  have crit (s : ℝ) (hs : s ∈ I) : F (s,0) ∈ {y ∈ closure Ω | grad ψ y = 0} :=
    axis ▸ mem_image_of_mem (fun t : ℝ => F (t,0)) hs
  obtain ⟨l,ln,period,action⟩ := strongQS_circle_flow_turn_data ho he hq an rp circle patch d0
    (fun q m => (actual q m).2.1) (fun t ht => (crit t ht).2) it (loop 0 d0)
  let rot := tokamakTurnEquiv (l • a)
  have smooth : ContDiffOn ℝ ∞ (fun s => (rot s : V →L[ℝ] V)) I := (tokamakTurn_smooth _).contDiffOn
  have columns s hs (v : ℝ × ℝ) := (action s hs).2 (0,v)
  have average := tokamak_flow_average_first_jet patch.timeOpen isOpen_ball patch.timeConvex
    patch.zeroMem it hT.ne' d0 fs rot smooth o (F (0,0)) (fun s hs => (action s hs).1) columns
  refine ⟨I,r,T,H,l,F,hr,hT,it,hH,ln,period,patch,fs,average.2.2.2.1,axis,loop,bs,
    fun q m => (actual q m).2,?_⟩
  intro t ht
  have both := average.2.2.2.2 t ht
  let z : Cyl := (t,0)
  let A := tokamakFlowAverage T rot o F
  obtain ⟨G,mark,dG,left,right,base,deriv⟩ := tokamak_flow_average_inverse_first_jet
    patch.timeOpen isOpen_ball patch.timeConvex patch.zeroMem it hT.ne' d0 fs rot smooth o
    (F (0,0)) (fun s hs => (action s hs).1) columns ht (actual z ⟨ht,d0⟩).1
  have nb := (patch.timeOpen.prod isOpen_ball).mem_nhds (show z ∈ I ×ˢ ball (0 : ℝ × ℝ) r from ⟨ht,d0⟩)
  have sa := average.2.2.2.1.contDiffAt nb
  have sf := fs.contDiffAt nb
  have sb := bs.contDiffAt (Metric.isOpen_ball.mem_nhds d0)
  have inside : ∀ᶠ q in 𝓝 z, fderiv ℝ F q (generatorChartMagnetic F B q.2) = B (F q) :=
    Filter.mem_of_superset nb fun q m => (actual q m).2.2.2.1
  obtain ⟨sref,push⟩ := tokamak_flow_average_pushforward_germ (R := rot) (T := T) (o := o)
    mark dG sa sf sb left right inside
  have commute := tokamak_flow_average_reference_commutes (v := l • a) (o := o) (F := F)
    (T := T) (z := z) mark (sa.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (dG.of_le (by simp)) (sb.of_le (by simp)) left right
  exact ⟨both.1,both.2,G,mark,dG,left,right,base,deriv,sref,push,commute⟩

#print axioms strongQS_circle_actual_average
end QSR.Target
