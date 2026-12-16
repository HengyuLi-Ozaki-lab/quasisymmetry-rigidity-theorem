import QSR.TokamakRealAverage
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual smooth coordinates on the orbit space of the averaged rotation:
squared distance to the centre and height along the axis. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.Rotation Set Filter Function Matrix Metric
open scoped Topology ContDiff

def tokamakOrbitLabels (a o : V) (R₂ : ℝ) (y : V) : Plane :=
  ((y-o) ⬝ᵥ (y-o) - R₂,a ⬝ᵥ (y-o))

private theorem normal_label_deriv (a o y : V) (R₂ : ℝ) :
    HasFDerivAt (tokamakOrbitLabels a o R₂)
      ((2 • dotCLM (y-o)).prod (dotCLM a)) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const o
  have d := ((dotCLM.hasFDerivAt_of_bilinear h h).sub_const R₂).prodMk
    ((dotCLM a).hasFDerivAt.comp y h)
  convert d using 1
  ext v : 1
  apply Prod.ext
  · change (2:ℕ) • ((y-o) ⬝ᵥ v) = (y-o) ⬝ᵥ v + v ⬝ᵥ (y-o)
    rw [dotProduct_comm v (y-o),two_nsmul]
  · rfl

/-- The transverse section of a regular rotation chart has nonsingular physical
orbit labels. The angular column drops out, including for a tilted section. -/
theorem tokamak_orbit_labels_local_inverse {a o : V} {R₂ : ℝ} {A : Cyl → V}
    (da : ContDiffAt ℝ ∞ A (0,0)) (onto : Surjective (fderiv ℝ A (0,0)))
    (an : a ≠ 0) (rp : 0 < R₂) (perp : a ⬝ᵥ (A (0,0)-o) = 0)
    (radius : (A (0,0)-o) ⬝ᵥ (A (0,0)-o) = R₂)
    (tangent : ∃ l : ℝ, fderiv ℝ A (0,0) et = l • K a o (A (0,0))) :
    let N := fun w : Plane => tokamakOrbitLabels a o R₂ (A (0,w))
    N 0 = 0 ∧ ContDiffAt ℝ ∞ N 0 ∧ Bijective (fderiv ℝ N 0) ∧
      ∃ S : Plane → Plane, S 0 = 0 ∧ ContDiffAt ℝ ∞ S 0 ∧
        (∀ᶠ w in 𝓝 0, S (N w) = w) ∧ (∀ᶠ p in 𝓝 0, N (S p) = p) := by
  intro N
  let x := A (0,0) - o
  let M := (2 • dotCLM x).prod (dotCLM a)
  let L := fderiv ℝ A (0,0)
  have ns : ContDiffAt ℝ ∞ N 0 := by
    have ds : ContDiffAt ℝ ∞ (fun w : Plane => A (0,w)) 0 :=
      da.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have dr := ds.sub (contDiffAt_const (c := o))
    have sq := ((dotCLM.contDiff.contDiffAt.comp 0 dr).clm_apply dr).sub (contDiffAt_const (c := R₂))
    exact sq.prodMk ((dotCLM a).contDiff.contDiffAt.comp 0 dr)
  have d := ((normal_label_deriv a o (A (0,0)) R₂).comp (0,0)
    (da.differentiableAt (by simp)).hasFDerivAt).comp (0:Plane) (hasFDerivAt_prodMk_right (0:ℝ) (0:Plane))
  have derivative (v : Plane) : fderiv ℝ N 0 v = M (L (0,v)) := DFunLike.congr_fun d.fderiv v
  obtain ⟨l,tan⟩ := tangent
  have ann (s : ℝ) : M (L (s,0)) = 0 := by
    have idt : ((s,0) : Cyl) = s • et := by simp [et]
    rw [idt,map_smul,show L et = _ from tan,map_smul,map_smul]
    have k : M (K a o (A (0,0))) = 0 := by
      apply Prod.ext
      · change (2:ℕ) • (x ⬝ᵥ (a ×₃ x)) = 0
        rw [dot_cross_self,smul_zero]
      · exact dot_self_cross _ _
    rw [k,smul_zero,smul_zero]
  have surj : Surjective (fderiv ℝ N 0) := by
    rintro ⟨r,z⟩
    have aa : a ⬝ᵥ a ≠ 0 := dotProduct_self_eq_zero.not.mpr an
    let v := (r/(2*R₂)) • x + (z/(a ⬝ᵥ a)) • a
    have p : M v = (r,z) := by
      apply Prod.ext
      · change (2:ℕ) • (x ⬝ᵥ v) = r
        simp only [v,dotProduct_add,dotProduct_smul,smul_eq_mul,two_nsmul,x,radius,
          dotProduct_comm (A (0,0)-o) a,perp,mul_zero,add_zero]
        field_simp
        nlinarith [rp.ne']
      · change a ⬝ᵥ v = z
        simp only [v,dotProduct_add,dotProduct_smul,smul_eq_mul,x,perp,mul_zero,zero_add,div_mul_cancel₀ _ aa]
    obtain ⟨⟨s,w⟩,hv⟩ := onto v
    have sum : ((s,w) : Cyl) = (s,0)+(0,w) := by simp
    change L (s,w) = v at hv
    rw [← hv,sum,map_add,map_add,ann,zero_add] at p
    exact ⟨w,(derivative w).trans p⟩
  have bij : Bijective (fderiv ℝ N 0) := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ N 0).toLinearMap) rfl).mpr surj,surj⟩
  let e := (LinearEquiv.ofBijective (fderiv ℝ N 0).toLinearMap bij).toContinuousLinearEquiv
  have de : HasFDerivAt N (e : Plane →L[ℝ] Plane) 0 := (ns.differentiableAt (by simp)).hasFDerivAt
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have mark : N 0 = 0 := by
    change ((_,_) : Plane) = (0,0)
    exact Prod.ext (sub_eq_zero.mpr radius) perp
  have strict := ns.hasStrictFDerivAt' de one
  let S := ns.localInverse de one
  have smark : S (N 0) = 0 := ns.localInverse_apply_image de one
  have ss : ContDiffAt ℝ ∞ S (N 0) := ns.to_localInverse de one
  have rr : ∀ᶠ p in 𝓝 (N 0), N (S p) = p := strict.eventually_right_inverse
  rw [mark] at smark ss rr
  exact ⟨mark,ns,bij,S,smark,ss,strict.eventually_left_inverse,rr⟩
#print axioms tokamak_orbit_labels_local_inverse

/-- Convert the squared-distance offset and unnormalised height to genuine
cylindrical radius offset and signed Euclidean height. -/
def tokamakRadiusHeight (R d : ℝ) (q : Plane) : Plane :=
  (Real.sqrt (R^2 + q.1 - (q.2 / d)^2) - R, q.2/d)

def tokamakRadiusHeightInverse (R d : ℝ) (p : Plane) : Plane :=
  ((R+p.1)^2+p.2^2-R^2,d*p.2)

/-- Both radial-height maps define smooth inverse germs at the circular axis. -/
theorem tokamak_radius_height_germs {R d : ℝ} (hR : 0 < R) (hd : d ≠ 0) :
    let c := tokamakRadiusHeight R d
    let k := tokamakRadiusHeightInverse R d
    c 0 = 0 ∧ k 0 = 0 ∧ ContDiffAt ℝ ∞ c 0 ∧ ContDiffAt ℝ ∞ k 0 ∧
      (∀ᶠ q in 𝓝 0, k (c q) = q) ∧ (∀ᶠ p in 𝓝 0, c (k p) = p) := by
  intro c k
  let s := fun q : Plane => R^2 + q.1 - (q.2/d)^2
  have ds : ContDiff ℝ ∞ s := (contDiff_const.add contDiff_fst).sub ((contDiff_snd.div_const d).pow 2)
  have s₀ : 0 < s 0 := by simpa [s] using sq_pos_of_pos hR
  have pos : ∀ᶠ q in 𝓝 0, 0 < s q := ds.continuous.continuousAt (Ioi_mem_nhds s₀)
  have first : Continuous (fun p : Plane => R+p.1) := continuous_const.add continuous_fst
  have posR : ∀ᶠ p in 𝓝 (0:Plane), 0 < R+p.1 :=
    first.continuousAt (Ioi_mem_nhds (by simpa using hR))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [c,tokamakRadiusHeight,Real.sqrt_sq hR.le]
  · simp [k,tokamakRadiusHeightInverse]
  · exact ((ds.contDiffAt.sqrt s₀.ne').sub contDiffAt_const).prodMk (contDiffAt_snd.div_const d)
  · exact ((((contDiffAt_const.add contDiffAt_fst).pow 2).add (contDiffAt_snd.pow 2)).sub contDiffAt_const).prodMk
      (contDiffAt_const.mul contDiffAt_snd)
  · filter_upwards [pos] with q hq
    apply Prod.ext
    · change (R+(Real.sqrt (s q)-R))^2+(q.2/d)^2-R^2=q.1
      have h := Real.sq_sqrt hq.le
      dsimp [s] at h ⊢
      linarith only [h]
    · change d*(q.2/d)=q.2
      field_simp
  · filter_upwards [posR] with p hp
    have hz : d*p.2/d=p.2 := by field_simp
    apply Prod.ext
    · change Real.sqrt (R^2 + ((R+p.1)^2+p.2^2-R^2)-(d*p.2/d)^2)-R=p.1
      rw [hz,show R^2+((R+p.1)^2+p.2^2-R^2)-p.2^2=(R+p.1)^2 by ring,Real.sqrt_sq hp.le]
      ring
    · exact hz

#print axioms tokamak_radius_height_germs

theorem tokamak_physical_normal_inverse_of_orbit_inverse {N : Plane → Plane} (n₀ : N 0 = 0)
    (dn : ContDiffAt ℝ ∞ N 0) {S : Plane → Plane} (s₀ : S 0 = 0)
    (ds : ContDiffAt ℝ ∞ S 0) (left : ∀ᶠ w in 𝓝 0, S (N w) = w) (right : ∀ᶠ q in 𝓝 0, N (S q) = q)
    {R d : ℝ} (hR : 0 < R) (hd : d ≠ 0) :
    let P := tokamakRadiusHeight R d ∘ N
    P 0 = 0 ∧ ContDiffAt ℝ ∞ P 0 ∧ ∃ S' : Plane → Plane, S' 0 = 0 ∧ ContDiffAt ℝ ∞ S' 0 ∧
      (∀ᶠ w in 𝓝 0, S' (P w) = w) ∧ (∀ᶠ p in 𝓝 0, P (S' p) = p) := by
  let c := tokamakRadiusHeight R d
  let k := tokamakRadiusHeightInverse R d
  obtain ⟨c₀,k₀,dc,dk,lc,rc⟩ := tokamak_radius_height_germs hR hd
  have tn : Tendsto N (𝓝 0) (𝓝 0) := by
    simpa only [n₀] using (show Tendsto N (𝓝 0) (𝓝 (N 0)) from dn.continuousAt)
  have tk : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [show k 0 = 0 from k₀] using (show Tendsto k (𝓝 0) (𝓝 (k 0)) from dk.continuousAt)
  refine ⟨by simp [n₀,c₀],(show ContDiffAt ℝ ∞ c (N 0) from by rw [n₀]; exact dc).comp 0 dn,
    S ∘ k,by simp [k,k₀,s₀],(show ContDiffAt ℝ ∞ S (k 0) from by rw [show k 0 = 0 from k₀]; exact ds).comp 0 dk,?_,?_⟩
  · filter_upwards [tn.eventually lc,left] with w e h
    change S (k (c (N w))) = w
    rw [show k (c (N w)) = N w from e,h]
  · filter_upwards [tk.eventually right,rc] with p e h
    change c (N (S (k p))) = p
    rw [show N (S (k p)) = k p from e]
    exact h

/-- On the same averaged circle chart constructed from the original fields the
two actual orbit labels are independent of time and invert the magnetic
labels on an open neighbourhood of the transverse origin. -/
theorem strongQS_circle_actual_orbit_labels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∃ (I : Set ℝ) (r T l : ℝ) (F : Cyl → V),
      let b := l • a
      let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
      let N := fun w : Plane => tokamakOrbitLabels b o R₂ (A (0,w))
      0 < r ∧ 0 < T ∧ l ≠ 0 ∧ GeneratorFlowPatch Ω u I (ball (0:Plane) r) F ∧
        (∀ w ∈ ball (0:Plane) r, F (T,w) = F (0,w)) ∧
        (∀ q : Cyl, tokamakOrbitLabels b o R₂ (A q) = N q.2) ∧
        N 0 = 0 ∧ ContDiffAt ℝ ∞ N 0 ∧ Bijective (fderiv ℝ N 0) ∧
        ∃ S : Plane → Plane, S 0 = 0 ∧ ContDiffAt ℝ ∞ S 0 ∧
          (∀ᶠ w in 𝓝 0, S (N w) = w) ∧ (∀ᶠ p in 𝓝 0, N (S p) = p) := by
  obtain ⟨I,r,T,H,l,F,hr,ht,_,_,ln,_,patch,_,asmooth,axis,loop,_,_,atAxis⟩ :=
    strongQS_circle_actual_average ho he hq an rp circle
  let b := l • a
  let U := tokamakTurnEquiv b
  let A := tokamakFlowAverage T U o F
  let m := tokamakFlowMean T U o F
  let q : Cyl := (0,0)
  have nb := (patch.timeOpen.prod isOpen_ball).mem_nhds
    (show q ∈ I ×ˢ ball (0:Plane) r from ⟨patch.zeroMem,mem_ball_self hr⟩)
  have da : ContDiffAt ℝ ∞ A q := asmooth.contDiffAt nb
  obtain ⟨center,_,G,gmark,sg,_,right,_⟩ := atAxis 0 patch.zeroMem
  have dA := (da.differentiableAt (by simp)).hasFDerivAt
  have dg := (sg.differentiableAt (by simp)).hasFDerivAt
  have sur : Surjective (fderiv ℝ A q) := by
    have atG : HasFDerivAt A (fderiv ℝ A q) (G (A q)) := gmark.symm ▸ dA
    have inv : A ∘ G =ᶠ[𝓝 (A q)] id := right
    have eqn := (atG.comp (A q) dg).congr_of_eventuallyEq inv.symm
    intro v
    exact ⟨fderiv ℝ G (A q) v,DFunLike.congr_fun (eqn.unique (hasFDerivAt_id (A q))) v⟩
  have point : F q ∈ {y ∈ closure Ω | grad ψ y = 0} :=
    axis ▸ mem_image_of_mem _ patch.zeroMem
  have cir := (circle _).mp point
  have orth : b ⬝ᵥ (A q-o) = 0 := by
    change (l • a) ⬝ᵥ (A q-o) = 0
    rw [show A q = F q from center,smul_dotProduct,cir.1,smul_zero]
  have rad : (A q-o) ⬝ᵥ (A q-o) = R₂ := by rw [show A q = F q from center,cir.2]
  have column : fderiv ℝ A q et = K b o (A q) := by
    have arg : HasDerivAt (fun t : ℝ => (t,(0:Plane))) et 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0:Plane))
    have path : HasDerivAt (fun t : ℝ => o + tokamakTurn b t (m 0)) (fderiv ℝ A q et) 0 :=
      dA.comp_hasDerivAt (f := fun t : ℝ => (t,(0:Plane))) 0 arg
    have same := path.unique ((tokamakTurn_path b (m 0) 0).const_add o)
    change fderiv ℝ A q et = b ×₃ ((o + tokamakTurn b 0 (m 0))-o)
    rw [add_sub_cancel_left]
    exact same
  refine ⟨I,r,T,l,F,hr,ht,ln,patch,loop,?_,tokamak_orbit_labels_local_inverse da sur
    (smul_ne_zero ln an) rp orth rad ⟨1,by simpa using column⟩⟩
  intro z
  have met := (tokamakTurn_rigid b z.1).1
  have fixb := (tokamakTurn_rigid b z.1).2.2 b (cross_self _)
  have v0 : A (0,z.2)-o = m z.2 := by
    change (o + tokamakTurn b 0 (m z.2))-o = m z.2
    rw [add_sub_cancel_left,tokamakTurn_zero]
    rfl
  have vz : A z-o = tokamakTurn b z.1 (m z.2) := add_sub_cancel_left _ _
  change ((A z-o) ⬝ᵥ (A z-o)-R₂,b ⬝ᵥ (A z-o)) = ((A (0,z.2)-o) ⬝ᵥ (A (0,z.2)-o)-R₂,b ⬝ᵥ (A (0,z.2)-o))
  rw [vz,v0,met]
  refine Prod.ext ?_ ?_
  · rfl
  change b ⬝ᵥ tokamakTurn b z.1 (m z.2) = b ⬝ᵥ m z.2
  exact (congrArg (fun v : V => v ⬝ᵥ tokamakTurn b z.1 (m z.2)) fixb.symm).trans (met b _)

#print axioms strongQS_circle_actual_orbit_labels

/-- Physical radial offset and signed height of a point with respect to the
circle, using the actual oriented angular velocity for the vertical direction. -/
def tokamakPhysicalNormal (b o : V) (R₂ : ℝ) (y : V) : Plane :=
  tokamakRadiusHeight (Real.sqrt R₂) (Real.sqrt (b ⬝ᵥ b)) (tokamakOrbitLabels b o R₂ y)

theorem tokamak_physical_normal_formula (b o : V) {R₂ : ℝ} (rp : 0 ≤ R₂) (y : V) :
    let Y := (b ⬝ᵥ (y-o)) / Real.sqrt (b ⬝ᵥ b)
    tokamakPhysicalNormal b o R₂ y = (Real.sqrt ((y-o) ⬝ᵥ (y-o) - Y^2) - Real.sqrt R₂,Y) := by
  dsimp [tokamakPhysicalNormal,tokamakRadiusHeight,tokamakOrbitLabels]
  rw [Real.sq_sqrt rp]
  congr 3
  ring

/-- The original circular strong-QS data yield a single smooth invertible
physical radial-height relabelling of the transverse magnetic disk. Every
angle of the same actual averaged chart has precisely these two coordinates. -/
theorem strongQS_circle_actual_physical_normal {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∃ (I : Set ℝ) (r T l : ℝ) (F : Cyl → V),
      let b := l • a
      let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
      let P := fun w : Plane => tokamakPhysicalNormal b o R₂ (A (0,w))
      0 < r ∧ 0 < T ∧ l ≠ 0 ∧ GeneratorFlowPatch Ω u I (ball (0:Plane) r) F ∧
        (∀ w ∈ ball (0:Plane) r, F (T,w) = F (0,w)) ∧
        (∀ q : Cyl, tokamakPhysicalNormal b o R₂ (A q) = P q.2) ∧
        P 0 = 0 ∧ ContDiffAt ℝ ∞ P 0 ∧ ∃ S : Plane → Plane, S 0 = 0 ∧ ContDiffAt ℝ ∞ S 0 ∧
          (∀ᶠ w in 𝓝 0, S (P w) = w) ∧ (∀ᶠ p in 𝓝 0, P (S p) = p) := by
  obtain ⟨I,r,T,l,F,hr,ht,ln,patch,loop,inv,mark,dn,_,S,s₀,ds,left,right⟩ :=
    strongQS_circle_actual_orbit_labels ho he hq an rp circle
  let b := l • a
  have bb : 0 < b ⬝ᵥ b := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr (smul_ne_zero ln an)))
  refine ⟨I,r,T,l,F,hr,ht,ln,patch,loop,fun q => congrArg (tokamakRadiusHeight (Real.sqrt R₂) (Real.sqrt (b ⬝ᵥ b))) (inv q),?_⟩
  exact tokamak_physical_normal_inverse_of_orbit_inverse mark dn s₀ ds left right (Real.sqrt_pos.mpr rp) (Real.sqrt_pos.mpr bb).ne'

#print axioms tokamak_physical_normal_inverse_of_orbit_inverse
#print axioms tokamak_physical_normal_formula
#print axioms strongQS_circle_actual_physical_normal
end QSR.Target
