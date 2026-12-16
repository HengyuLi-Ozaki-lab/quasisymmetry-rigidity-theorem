import QSR.TokamakPullbackRemainder
import QSR.TokamakStrainMean

/-! The exact geometric volume and magnetic covector pullbacks on the lifted
physical cylinder imply every induction row for the actual displacement.
The input uses angular invariance of the nonlinear pullbacks. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Matrix QSR.CircleElimination
open scoped ContDiff Topology Matrix

def cylindricalVolumePullback (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) : ℝ :=
  (1 + cylindricalGradient R r f z q).det

def cylindricalCovectorPullback (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) : Fin 3 → ℝ :=
  let J := 1 + cylindricalGradient R r f z q
  (J.transpose * J).mulVec ![br q,bt q,bz q]

private def linearStrain (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) : Fin 3 → ℝ :=
  ![cylindricalStrainX R br bt bz r f z q, cylindricalStrainT R br bt bz r f z q,
    cylindricalStrainZ R br bt bz r f z q]

private theorem smooth_linear {U : Set Cyl} (hu : IsOpen U) {R : ℝ} (hR : ∀ q ∈ U, R+q.2.1 ≠ 0)
    {br bt bz r f z : Cyl → ℝ} (hbr : ContDiffOn ℝ ∞ br U) (hbt : ContDiffOn ℝ ∞ bt U)
    (hbz : ContDiffOn ℝ ∞ bz U) (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ContDiffOn ℝ ∞ z U) :
    ContDiffOn ℝ ∞ (cylindricalDiv R r f z) U ∧
    ∀ i, ContDiffOn ℝ ∞ (fun q => linearStrain R br bt bz r f z q i) U := by
  have hi : ContDiffOn ℝ ∞ (inverseRadius R) U :=
    (contDiffOn_const.add (contDiff_fst.comp contDiff_snd).contDiffOn).inv hR
  have d {g : Cyl → ℝ} (s : ContDiffOn ℝ ∞ g U) (v : Cyl) :
      ContDiffOn ℝ ∞ (dir v g) U := smooth_iter hu s v 1
  have tt := (d hf et).add hr
  have xt := (d hf ex).add (hi.mul ((d hr et).sub hf))
  have xz := (d hr ey).add (d hz ex)
  have tz := (d hf ey).add (hi.mul (d hz et))
  refine ⟨((d hr ex).add (d hz ey)).add (hi.mul tt),?_⟩
  intro i
  fin_cases i
  · exact ((hbr.mul ((d hr ex).add (d hr ex))).add (hbt.mul xt)).add (hbz.mul xz)
  · exact ((hbr.mul xt).add (hbt.mul (hi.mul (tt.add tt)))).add (hbz.mul tz)
  · exact ((hbr.mul xz).add (hbt.mul tz)).add (hbz.mul ((d hz ey).add (d hz ey)))

private theorem volume_linear_remainder (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) :
    cylindricalDiv R r f z q + volumeRemainder R r f z q =
    cylindricalVolumePullback R r f z q - 1 := by
  simp only [volumeRemainder,cylindricalVolumePullback]
  rw [gradient_trace]
  ring

private theorem covector_linear_remainder (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) (i : Fin 3) :
    linearStrain R br bt bz r f z q i + covectorRemainder R br bt bz r f z q i =
      cylindricalCovectorPullback R br bt bz r f z q i - ![br q,bt q,bz q] i := by
  have h := congrFun (gradient_metric_expansion R br bt bz r f z q) i
  rw [gradient_symmetric_contraction] at h
  change cylindricalCovectorPullback R br bt bz r f z q i =
    ![br q,bt q,bz q] i + linearStrain R br bt bz r f z q i +
      covectorRemainder R br bt bz r f z q i at h
  linarith

/-- Invariance of the actual pullbacks, zero physical means of the three
displacement components, and the reference field's zeroth and first layers
imply the full induction predicate used by the analytic tokamak output theorem. -/
theorem physicalEquations_of_invariant_pullbacks {D : Set Plane} (hd : IsOpen D)
    (center : (0 : Plane) ∈ D) {T R B : ℝ} (hT : T ≠ 0)
    (hR : ∀ w ∈ D, R+w.1 ≠ 0) {L : M} {b₁ : Term} {br bt bz r f z : Cyl → ℝ}
    (hbr : ContDiffOn ℝ ∞ br (univ ×ˢ D)) (hbt : ContDiffOn ℝ ∞ bt (univ ×ˢ D))
    (hbz : ContDiffOn ℝ ∞ bz (univ ×ˢ D)) (hr : ContDiffOn ℝ ∞ r (univ ×ˢ D))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) (hz : ContDiffOn ℝ ∞ z (univ ×ˢ D))
    (mr : AngularMeanZero T D r) (mf : AngularMeanZero T D f) (mz : AngularMeanZero T D z)
    (seam : ∀ w ∈ D, r (T,w) = r (0,w) ∧ f (T,w) = f (0,w) ∧ z (T,w) = z (0,w))
    (refFixed : ∀ w ∈ D, ∀ s : ℝ, br (s,w) = br (0,w) ∧ bt (s,w) = bt (0,w) ∧ bz (s,w) = bz (0,w))
    (volInv : AngleIndependent D (cylindricalVolumePullback R r f z))
    (metricInv : ∀ i, AngleIndependent D (fun q => cylindricalCovectorPullback R br bt bz r f z q i))
    (axisField : ∀ φ : ℝ, br (φ,(0,0)) = 0 ∧ bt (φ,(0,0)) = B ∧ bz (φ,(0,0)) = 0)
    (linearField : ∀ φ p, transverseTerm 1 br φ p = linR L p ∧
      transverseTerm 1 bt φ p = b₁ φ p ∧ transverseTerm 1 bz φ p = linZ L p) :
    PhysicalEquations B R L b₁ r f z := by
  let U : Set Cyl := univ ×ˢ D
  have hu : IsOpen U := isOpen_univ.prod hd
  have axis (φ : ℝ) : (φ,(0,0)) ∈ U := ⟨trivial,center⟩
  have radius (q : Cyl) (hq : q ∈ U) := hR q.2 hq.2
  have smooth := smooth_linear hu radius hbr hbt hbz hr hf hz
  obtain ⟨meanD,meanX,meanT,meanZ⟩ := cylindrical_linear_observations_angular_mean hd T R
    br bt bz r f z hr hf hz mr mf mz seam refFixed
  have meanS (i : Fin 3) : AngularMeanZero T D (fun q => linearStrain R br bt bz r f z q i) := by
    fin_cases i
    · exact meanX
    · exact meanT
    · exact meanZ
  have fixedD : AngleIndependent D
      (fun q => cylindricalDiv R r f z q + volumeRemainder R r f z q) := by
    intro θ w hw
    simp only [volume_linear_remainder, volInv θ w hw]
  have fixedS (i : Fin 3) : AngleIndependent D
      (fun q => linearStrain R br bt bz r f z q i + covectorRemainder R br bt bz r f z q i) := by
    intro θ w hw
    obtain ⟨bx,bφ,by'⟩ := refFixed w hw θ
    simp only [covector_linear_remainder,metricInv i θ w hw,bx,bφ,by']
  apply physicalEquations_of_cylindrical_strain hu axis radius hbr hbt hbz hr hf hz axisField linearField
  intro j hj lower
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have rj : TransverseOrder U (n+1) r := ⟨hr,fun _ hi => (lower _ hi).1⟩
  have fj : TransverseOrder U (n+1) f := ⟨hf,fun _ hi => (lower _ hi).2.1⟩
  have zj : TransverseOrder U (n+1) z := ⟨hz,fun _ hi => (lower _ hi).2.2⟩
  have volumeOrder := volume_remainder_order hu axis radius rj fj zj
  have covOrder := covector_remainder_order hu axis radius rj fj zj hbr hbt hbz
    (fun φ => (axisField φ).1) (fun φ => (axisField φ).2.2)
  have divZero := zero_layer_of_invariant_sum hd hT center smooth.1 volumeOrder.smooth
    meanD fixedD (volumeOrder.zero n (by omega))
  have strainZero (i : Fin 3) (k : ℕ) (hk : k<n+(n+1)) :
      transverseTerm k (fun q => linearStrain R br bt bz r f z q i) = 0 :=
    zero_layer_of_invariant_sum hd hT center (smooth.2 i) (covOrder i).smooth
      (meanS i) (fixedS i) ((covOrder i).zero k hk)
  exact ⟨divZero, strainZero 0 n (by omega), strainZero 2 n (by omega),
    strainZero 1 (n+1) (by omega), strainZero 0 (n+1) (by omega), strainZero 2 (n+1) (by omega)⟩

#print axioms physicalEquations_of_invariant_pullbacks
end QSR.TokamakTaylor
