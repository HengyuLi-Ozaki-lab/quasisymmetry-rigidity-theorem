import QSR.TokamakStrainRows
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Vanishing orders of the nonlinear parts of the volume and magnetic
covector pullbacks, using the nine physical entries of the cylindrical
displacement gradient in its orthonormal frame. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Function Matrix
open scoped ContDiff Topology Matrix

/-- Vanishing of all homogeneous transverse layers of degree strictly below k,
together with smoothness on the chart where the differential identities hold. -/
structure TransverseOrder (U : Set Cyl) (k : ℕ) (s : Cyl → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ s U
  zero : ∀ i<k, transverseTerm i s = 0

section
variable {U : Set Cyl} (hu : IsOpen U) (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U)
    {f g : Cyl → ℝ} {m n : ℕ}

private theorem TransverseOrder.weaken (hf : TransverseOrder U m f) (h : n ≤ m) :
    TransverseOrder U n f := ⟨hf.smooth,fun _ hi => hf.zero _ (by omega)⟩

private theorem TransverseOrder.base (hf : ContDiffOn ℝ ∞ f U) : TransverseOrder U 0 f :=
  ⟨hf,fun _ hi => by omega⟩

private theorem TransverseOrder.one (hf : ContDiffOn ℝ ∞ f U) (h : ∀ φ : ℝ, f (φ,(0,0)) = 0) :
    TransverseOrder U 1 f := by
  refine ⟨hf,?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  funext φ p
  exact (transverseTerm_zero_apply f φ p).trans (h φ)

include hu axis in
private theorem TransverseOrder.add (hf : TransverseOrder U m f) (hg : TransverseOrder U m g) :
    TransverseOrder U m (fun q => f q + g q) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  intro i hi
  funext φ p
  rw [transverseTerm_add hu hf.smooth hg.smooth (axis φ), hf.zero _ hi,hg.zero _ hi]
  simp

include hu axis in
private theorem TransverseOrder.sub (hf : TransverseOrder U m f) (hg : TransverseOrder U m g) :
    TransverseOrder U m (fun q => f q - g q) := by
  refine ⟨hf.smooth.sub hg.smooth,?_⟩
  intro i hi
  funext φ p
  rw [transverseTerm_sub hu hf.smooth hg.smooth (axis φ), hf.zero _ hi,hg.zero _ hi]
  simp

include hu axis in
private theorem TransverseOrder.mul (hf : TransverseOrder U m f) (hg : TransverseOrder U n g) :
    TransverseOrder U (m+n) (fun q => f q*g q) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro i hi
  funext φ p
  exact congrFun (transverseTerm_mul_zero_lt hu hf.smooth hg.smooth (axis φ)
    (fun _ hk => congrFun (hf.zero _ hk) φ) (fun _ hk => congrFun (hg.zero _ hk) φ) i hi) p

include hu axis in
private theorem TransverseOrder.scale (hf : TransverseOrder U m f) (hg : ContDiffOn ℝ ∞ g U) :
    TransverseOrder U m (fun q => g q*f q) := by
  simpa only [Nat.zero_add] using (TransverseOrder.base hg).mul hu axis hf

include hu axis in
private theorem TransverseOrder.dirX (hf : TransverseOrder U (n+1) f) :
    TransverseOrder U n (dir ex f) := by
  refine ⟨by simpa using smooth_iter hu hf.smooth ex 1,?_⟩
  intro i hi
  funext φ p
  rw [← dx_transverseTerm_succ hu hf.smooth i (axis φ), hf.zero (i+1) (by omega)]
  simp [QSR.CircleElimination.dx]

include hu in
private theorem TransverseOrder.dirY (hf : TransverseOrder U (n+1) f) :
    TransverseOrder U n (dir ey f) := by
  refine ⟨by simpa using smooth_iter hu hf.smooth ey 1,?_⟩
  intro i hi
  funext φ p
  rw [← dy_transverseTerm_succ, hf.zero (i+1) (by omega)]
  simp [QSR.CircleElimination.dy]

include hu axis in
private theorem TransverseOrder.dirT (hf : TransverseOrder U n f) :
    TransverseOrder U n (dir et f) := by
  refine ⟨by simpa using smooth_iter hu hf.smooth et 1,?_⟩
  intro i hi
  funext φ p
  rw [← dangle_transverseTerm hu hf.smooth i (axis φ), hf.zero i hi]
  simp [QSR.CircleElimination.dangle]
end

/-- Columns correspond to e_R,e_θ,e_Z and use the exact radius R+X. -/
def cylindricalGradient (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![dir ex r q, inverseRadius R q * (dir et r q-f q), dir ey r q;
     dir ex f q, inverseRadius R q * (dir et f q+r q), dir ey f q;
     dir ex z q, inverseRadius R q * dir et z q, dir ey z q]

/-- Exactly the part of the volume pullback beyond the constant and linear terms. -/
def volumeRemainder (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) : ℝ :=
  let T := cylindricalGradient R r f z q
  (1 + T).det - 1 - T.trace

/-- Applying the two matrix-vector products retains the stronger azimuth-column
order inside T B, before applying the transpose. -/
def covectorRemainder (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) : Fin 3 → ℝ :=
  let T := cylindricalGradient R r f z q
  T.transpose.mulVec (T.mulVec ![br q,bt q,bz q])

/-- The matrix trace is exactly the scalar used in the six physical equations. -/
theorem gradient_trace (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) :
    (cylindricalGradient R r f z q).trace = cylindricalDiv R r f z q := by
  simp [cylindricalGradient, cylindricalDiv, Matrix.trace, Fin.sum_univ_three]
  ring

/-- Symmetric contraction of this same matrix reproduces the three physical
strain components used in the homogeneous extraction. -/
theorem gradient_symmetric_contraction (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) :
    let T := cylindricalGradient R r f z q
    (T + T.transpose).mulVec ![br q,bt q,bz q] =
      ![cylindricalStrainX R br bt bz r f z q, cylindricalStrainT R br bt bz r f z q,
        cylindricalStrainZ R br bt bz r f z q] := by
  funext i
  fin_cases i <;>
    simp [cylindricalGradient, cylindricalStrainX, cylindricalStrainT, cylindricalStrainZ,
      mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Exact physical magnetic covector pullback in the orthonormal basis. -/
theorem gradient_metric_expansion (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) :
    let T := cylindricalGradient R r f z q
    let v := ![br q,bt q,bz q]
    ((1+T).transpose * (1+T)).mulVec v =
      v + (T+T.transpose).mulVec v + covectorRemainder R br bt bz r f z q := by
  let T := cylindricalGradient R r f z q
  let v := ![br q,bt q,bz q]
  have expand : (1+T).transpose*(1+T) = 1+(T+T.transpose)+T.transpose*T := by
    simp [Matrix.transpose_add, add_mul,mul_add,add_assoc,add_left_comm,add_comm]
  change ((1+T).transpose*(1+T)).mulVec v = v + (T+T.transpose).mulVec v + T.transpose.mulVec (T.mulVec v)
  rw [expand,add_mulVec,add_mulVec,one_mulVec,mulVec_mulVec]

section
variable {U : Set Cyl} (hu : IsOpen U) (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U)
    {R : ℝ} (hR : ∀ q ∈ U, R+q.2.1 ≠ 0) {r f z br bt bz : Cyl → ℝ} {n : ℕ}
    (hr : TransverseOrder U (n+1) r) (hf : TransverseOrder U (n+1) f) (hz : TransverseOrder U (n+1) z)
include hu axis hR hr hf hz

private theorem gradient_orders :
    (∀ a b, TransverseOrder U n (fun q => cylindricalGradient R r f z q a b)) ∧
    (∀ a, TransverseOrder U (n+1) (fun q => cylindricalGradient R r f z q a 1)) := by
  have hI : ContDiffOn ℝ ∞ (inverseRadius R) U :=
    (contDiffOn_const.add (contDiff_fst.comp contDiff_snd).contDiffOn).inv hR
  have tang : ∀ a, TransverseOrder U (n+1) (fun q => cylindricalGradient R r f z q a 1) := by
    intro a
    fin_cases a
    · exact ((hr.dirT hu axis).sub hu axis hf).scale hu axis hI
    · exact ((hf.dirT hu axis).add hu axis hr).scale hu axis hI
    · exact (hz.dirT hu axis).scale hu axis hI
  refine ⟨?_,tang⟩
  intro a b
  fin_cases b
  · fin_cases a
    · exact hr.dirX hu axis
    · exact hf.dirX hu axis
    · exact hz.dirX hu axis
  · exact (tang a).weaken (by omega)
  · fin_cases a
    · exact hr.dirY hu
    · exact hf.dirY hu
    · exact hz.dirY hu

omit hu axis hR hr hf hz in
/-- In determinant expansion, the six quadratic monomials are the sum of
principal 2 by 2 minors; all cubic terms have a 2 by 2 minor as a factor. -/
private theorem volume_polynomial (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (1+T).det-1-T.trace =
      ((T 0 0*T 1 1-T 0 1*T 1 0) + (T 0 0*T 2 2-T 0 2*T 2 0)) + (T 1 1*T 2 2-T 1 2*T 2 1)
      + ((T 0 0*(T 1 1*T 2 2-T 1 2*T 2 1)-T 0 1*(T 1 0*T 2 2-T 1 2*T 2 0))
        + T 0 2*(T 1 0*T 2 1-T 1 1*T 2 0)) := by
  simp [Matrix.det_fin_three,Matrix.trace, Fin.sum_univ_three, Matrix.one_apply]
  ring

/-- The volume remainder vanishes below degree 2n when the displacements vanish
below n+1. Its exact value is det(I + T) − 1 − tr(T). -/
theorem volume_remainder_order : TransverseOrder U (n+n) (volumeRemainder R r f z) := by
  let T := cylindricalGradient R r f z
  have orders := (gradient_orders hu axis hR hr hf hz).1
  have minor (a b c d : Fin 3) : TransverseOrder U (n+n)
      (fun q => T q a c*T q b d - T q a d*T q b c) :=
    ((orders a c).mul hu axis (orders b d)).sub hu axis ((orders a d).mul hu axis (orders b c))
  have m12 := minor 1 2 1 2
  have quad := ((minor 0 1 0 1).add hu axis (minor 0 2 0 2)).add hu axis m12
  have cub := ((m12.scale hu axis (orders 0 0).smooth).sub hu axis
    ((minor 1 2 0 2).scale hu axis (orders 0 1).smooth)).add hu axis
      ((minor 1 2 0 1).scale hu axis (orders 0 2).smooth)
  have eq := funext (fun q => volume_polynomial (T q))
  unfold volumeRemainder
  rw [show (fun q => (1+cylindricalGradient R r f z q).det - 1 - (cylindricalGradient R r f z q).trace)
    = _ from eq]
  exact quad.add hu axis cub

/-- The normal reference components vanish on the axis; pairing the tangential
reference component with the higher-order azimuth column yields TB of order n+1.
Pairing TB with each row of the transpose yields order n+(n+1). -/
theorem covector_remainder_order (hbr : ContDiffOn ℝ ∞ br U) (hbt : ContDiffOn ℝ ∞ bt U)
    (hbz : ContDiffOn ℝ ∞ bz U) (br0 : ∀ φ : ℝ, br (φ,(0,0)) = 0)
    (bz0 : ∀ φ : ℝ, bz (φ,(0,0)) = 0) (i : Fin 3) :
    TransverseOrder U (n+(n+1)) (fun q => covectorRemainder R br bt bz r f z q i) := by
  let T := cylindricalGradient R r f z
  let TB := fun q : Cyl => (T q).mulVec ![br q,bt q,bz q]
  obtain ⟨o,t⟩ := gradient_orders hu axis hR hr hf hz
  have tb (a : Fin 3) : TransverseOrder U (n+1) (fun q => TB q a) := by
    have x := (o a 0).mul hu axis (TransverseOrder.one hbr br0)
    have y := (t a).mul hu axis (TransverseOrder.base hbt)
    have z' := (o a 2).mul hu axis (TransverseOrder.one hbz bz0)
    simp only [Nat.add_zero] at y
    simpa [TB,T,mulVec,dotProduct,Fin.sum_univ_three,add_assoc] using (x.add hu axis y).add hu axis z'
  have component (a : Fin 3) := (o a i).mul hu axis (tb a)
  simpa [covectorRemainder,TB,T,mulVec,dotProduct,Fin.sum_univ_three,add_assoc,-mulVec_mulVec] using
    ((component 0).add hu axis (component 1)).add hu axis (component 2)
end

#print axioms gradient_trace
#print axioms gradient_symmetric_contraction
#print axioms gradient_metric_expansion
#print axioms volume_remainder_order
#print axioms covector_remainder_order
end QSR.TokamakTaylor
