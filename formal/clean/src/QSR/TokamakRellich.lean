import Mathlib.Analysis.Matrix
import QSR.TokamakPrincipalMatrix
import QSR.FluxTangentContact
import QSR.VacuumRank
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! A physical-space positive commutator identity before passing to polar
coordinates. Its coefficient-derivative terms retain angular coupling. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Set MeasureTheory
open scoped ContDiff Topology

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private def matrixAction : Jet →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun (A : Jet) (v : V) => A *ᵥ v)
      (fun _ _ _ => add_mulVec ..) (fun _ _ _ => smul_mulVec_assoc ..)
      (fun _ _ _ => mulVec_add ..) (fun _ _ _ => mulVec_smul ..)))

def div (F : Field) (x : V) : ℝ := (fieldJet F x).trace
def flux (A : V → Jet) (v : Scalar) (x : V) : V := A x *ᵥ grad v x

/-- Symmetric and skew parts of the conjugated divergence operator when
b=A∇φ and q=∇φ·b. The identity holds for arbitrary real b and q. -/
def symPart (A : V → Jet) (q v : Scalar) (x : V) : ℝ := div (flux A v) x + q x*v x
def skewPart (b : Field) (v : Scalar) (x : V) : ℝ := -2*(b x ⬝ᵥ grad v x) - div b x*v x

/-- The density has just a first derivative of div b + m. -/
def bulk (A : V → Jet) (b : Field) (q m v : Scalar) (x : V) : ℝ :=
  let u := grad v x
  let F := flux A v x
  4*(fderiv ℝ b x F ⬝ᵥ u) - 2*(u ⬝ᵥ (fderiv ℝ A x (b x) *ᵥ u)) +
    2*m x*(u ⬝ᵥ F) + 2*v x*fderiv ℝ (fun y => div b y + m y) x F +
    (2*fderiv ℝ q x (b x)-2*m x*q x)*(v x)^2

def boundaryFlux (A : V → Jet) (b : Field) (q m v : Scalar) (x : V) : V :=
  let u := grad v x
  let F := flux A v x
  (-4*(b x ⬝ᵥ u)-2*(div b x+m x)*v x) • F +
    (2*(u ⬝ᵥ F)-2*q x*(v x)^2) • b x

private theorem dot_d {f g : Field} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (w : V) :
    fderiv ℝ (fun z => f z ⬝ᵥ g z) x w =
      fderiv ℝ f x w ⬝ᵥ g x + f x ⬝ᵥ fderiv ℝ g x w := by
  change fderiv ℝ (fun z => dotCLM (f z) (g z)) x w = _
  rw [dotCLM.fderiv_of_bilinear hf hg]
  exact add_comm _ _

private theorem matrix_sym {M : Jet} (sym : M.IsSymm) (u w : V) :
    u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec,← mulVec_transpose,sym.eq,dotProduct_comm]

private theorem div_add {F G : Field} {x : V} (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) : div (fun z => F z + G z) x = div F x + div G x := by
  simp [div,fieldJet,Matrix.trace,Matrix.diag,fderiv_add hf hg,Finset.sum_add_distrib]

/-- Pointwise Cartesian Rellich identity with the exact divergence term. -/
theorem rellich_density {A : V → Jet} {b : Field} {q m v : Scalar} {x : V}
    (hA : DifferentiableAt ℝ A x) (sym : (A x).IsSymm) (hb : DifferentiableAt ℝ b x)
    (hd : DifferentiableAt ℝ (div b) x) (hq : DifferentiableAt ℝ q x) (hm : DifferentiableAt ℝ m x)
    (hv : ContDiffAt ℝ ∞ v x) :
    2*symPart A q v x*skewPart b v x - 2*m x*v x*symPart A q v x =
      bulk A b q m v x + div (boundaryFlux A b q m v) x := by
  let u := grad v
  let F := flux A v
  let g := fun z => b z ⬝ᵥ u z
  let e := fun z => u z ⬝ᵥ F z
  let c := fun z => div b z+m z
  let l := fun z => -4*g z-2*c z*v z
  let k := fun z => 2*e z-2*q z*(v z)^2
  have dv := hv.differentiableAt (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  have du : DifferentiableAt ℝ u x := coordGradient.differentiableAt.comp x
    ((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have dF : DifferentiableAt ℝ F x := by
    change DifferentiableAt ℝ (fun z => matrixAction (A z) (u z)) x
    exact (matrixAction.differentiableAt.comp x hA).clm_apply du
  have dg : DifferentiableAt ℝ g x := (dotCLM.differentiableAt.comp x hb).clm_apply du
  have de : DifferentiableAt ℝ e x := (dotCLM.differentiableAt.comp x du).clm_apply dF
  have dc : DifferentiableAt ℝ c x := hd.add hm
  have dl := ((dg.const_mul (-4)).sub ((dc.const_mul 2).mul dv) : DifferentiableAt ℝ l x)
  have dk := ((de.const_mul 2).sub ((hq.const_mul 2).mul (dv.pow 2)) : DifferentiableAt ℝ k x)
  have prodF (w : V) : fderiv ℝ F x w = A x *ᵥ fderiv ℝ u x w + (fderiv ℝ A x w) *ᵥ u x := by
    change fderiv ℝ (fun z => matrixAction (A z) (u z)) x w = _
    rw [matrixAction.fderiv_of_bilinear hA du]
    rfl
  have ddg := dot_d hb du (F x)
  have dde := dot_d du dF (b x)
  change fderiv ℝ g x (F x) = _ at ddg
  change fderiv ℝ e x (b x) = _ at dde
  rw [prodF,dotProduct_add,matrix_sym sym (u x)] at dde
  change fderiv ℝ e x (b x) = fderiv ℝ u x (b x) ⬝ᵥ F x +
    (fderiv ℝ u x (b x) ⬝ᵥ F x + _) at dde
  have hess : fderiv ℝ u x (b x) ⬝ᵥ F x = fderiv ℝ u x (F x) ⬝ᵥ b x := hess_direction hv _ _
  rw [hess] at dde
  have evalL : fderiv ℝ l x (F x) = -4*fderiv ℝ g x (F x) -
      2*fderiv ℝ c x (F x)*v x - 2*c x*(F x ⬝ᵥ u x) := by
    have H := ((dg.hasFDerivAt.const_mul (-4)).sub ((dc.hasFDerivAt.const_mul 2).mul dv.hasFDerivAt)).fderiv
    change fderiv ℝ (fun z => -4*g z-2*c z*v z) x (F x) = _
    rw [H,eval_grad]
    simp
    ring
  have evalK : fderiv ℝ k x (b x) = 2*fderiv ℝ e x (b x) -
      2*fderiv ℝ q x (b x)*(v x)^2 - 4*q x*v x*(b x ⬝ᵥ u x) := by
    have vp := dv.hasFDerivAt.mul dv.hasFDerivAt
    have H := ((de.hasFDerivAt.const_mul 2).sub ((hq.hasFDerivAt.const_mul 2).mul vp)).fderiv
    change fderiv ℝ (fun z => 2*e z-2*q z*(v z)^2) x (b x) = _
    simp only [pow_two] at H ⊢
    rw [H,eval_grad]
    simp
    ring
  have fluxDiv : div (boundaryFlux A b q m v) x =
      (fderiv ℝ l x (F x)+l x*div F x)+(fderiv ℝ k x (b x)+k x*div b x) := by
    change div (fun z => l z • F z + k z • b z) x = _
    rw [div_add (dl.smul dF) (dk.smul hb)]
    exact congrArg₂ (·+·) (QSR.VacuumRank.div_smul dl dF) (QSR.VacuumRank.div_smul dk hb)
  rw [fluxDiv,evalL,evalK,ddg,dde]
  change 2*(div F x + q x*v x)*(-2*(b x ⬝ᵥ u x)-div b x*v x) -
    2*m x*v x*(div F x+q x*v x) = _
  dsimp only [bulk,l,k,g,e,c,F,u]
  simp only [dotProduct_comm (flux A v x) (grad v x),dotProduct_comm (b x) (fderiv ℝ (grad v) x (flux A v x))]
  ring

open private traceDerivative trace_eq from QSR.TokamakDivCurlLaplacian

private theorem div_smooth {F : Field} {x : V} (h : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (div F) x := by
  unfold div
  rw [trace_eq]
  exact traceDerivative.contDiff.contDiffAt.comp _ (h.fderiv_right (by simp))

private theorem rellich_smooth {A : V → Jet} {b : Field} {q m v : Scalar} {x : V}
    (hA : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ b x) (hq : ContDiffAt ℝ ∞ q x)
    (hm : ContDiffAt ℝ ∞ m x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (boundaryFlux A b q m v) x ∧
      ContDiffAt ℝ ∞ (symPart A q v) x ∧ ContDiffAt ℝ ∞ (skewPart b v) x := by
  have gu : ContDiffAt ℝ ∞ (grad v) x := coordGradient.contDiff.contDiffAt.comp _ (hv.fderiv_right (by simp))
  have f : ContDiffAt ℝ ∞ (flux A v) x := by
    change ContDiffAt ℝ ∞ (fun z => matrixAction (A z) (grad v z)) x
    exact (matrixAction.contDiff.contDiffAt.comp _ hA).clm_apply gu
  have g := (dotCLM.contDiff.contDiffAt.comp _ hb).clm_apply gu
  have e := (dotCLM.contDiff.contDiffAt.comp _ gu).clm_apply f
  have d := div_smooth hb
  have left := (((contDiffAt_const (c := (-4:ℝ))).mul g).sub
    (((contDiffAt_const (c := (2:ℝ))).mul (d.add hm)).mul hv))
  have right := (((contDiffAt_const (c := (2:ℝ))).mul e).sub
    (((contDiffAt_const (c := (2:ℝ))).mul hq).mul (hv.pow 2)))
  exact ⟨(left.smul f).add (right.smul hb), (div_smooth f).add (hq.mul hv),
    (contDiffAt_const.mul g).sub (d.mul hv)⟩

private theorem away {A : V → Jet} {b : Field} {q m v : Scalar} {x : V}
    (out : x ∉ tsupport v) :
    boundaryFlux A b q m v =ᶠ[𝓝 x] 0 ∧ symPart A q v =ᶠ[𝓝 x] 0 ∧
      skewPart b v =ᶠ[𝓝 x] 0 ∧ bulk A b q m v =ᶠ[𝓝 x] 0 := by
  have z : v =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp out
  have u : grad v =ᶠ[𝓝 x] 0 := by
    filter_upwards [z.fderiv (𝕜 := ℝ)] with y hy
    ext i
    simp [grad,hy]
  have f : flux A v =ᶠ[𝓝 x] 0 := by
    filter_upwards [u] with y hy
    simp [flux,hy]
  have df : div (flux A v) =ᶠ[𝓝 x] 0 := by
    filter_upwards [f.fderiv (𝕜 := ℝ)] with y hy
    simp [div,fieldJet,Matrix.trace,Matrix.diag,hy]
  refine ⟨?_,?_,?_,?_⟩
  all_goals filter_upwards [z,u,f,df] with y zero gu ff dd
  all_goals simp [boundaryFlux,symPart,skewPart,bulk,zero,gu,ff,dd]

private theorem integral_div_zero {Z : Field} (sm : ContDiff ℝ ∞ Z) (compact : HasCompactSupport Z) :
    (∫ x, div Z x) = 0 := by
  let f (i : Fin 3) (x : V) := Z x i
  let h (i : Fin 3) (x : V) := fderiv ℝ (f i) x (basisVec i)
  have sf (i : Fin 3) : ContDiff ℝ ∞ (f i) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp sm
  have cf (i : Fin 3) : HasCompactSupport (f i) :=
    HasCompactSupport.of_support_subset_isCompact compact (fun x hx => subset_tsupport _ (fun z => hx (by simp [f,z])))
  have ih (i : Fin 3) : Integrable (h i) := by
    have dh : ContDiff ℝ ∞ (h i) := ((sf i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact dh.continuous.integrable_of_hasCompactSupport ((cf i).fderiv_apply ℝ (basisVec i))
  have ii (i : Fin 3) : (∫ x, h i x) = 0 := by
    have g := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : V => (1:ℝ)) (g := f i) (v := basisVec i)
      (by simp) (by simpa [h] using ih i) (by simpa using (sf i).continuous.integrable_of_hasCompactSupport (cf i))
      (differentiable_const _) ((sf i).differentiable (by simp))
    simpa [h] using g
  have tr (x : V) : div Z x = ∑ i, h i x := by
    change (∑ i : Fin 3, fderiv ℝ Z x (basisVec i) i) = _
    apply Finset.sum_congr rfl
    intro i _
    have d := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x
      (sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
    change (fderiv ℝ Z x (basisVec i)) i = fderiv ℝ (f i) x (basisVec i)
    exact (DFunLike.congr_fun d (basisVec i)).symm
  simp_rw [tr]
  rw [integral_finset_sum _ (fun i _ => ih i)]
  simp [ii]

/-- A compact test on a punctured physical ball only requires smoothness of
the coefficients at the test support. They may be singular at the centre. -/
theorem rellich_integrated {A : V → Jet} {b : Field} {q m v : Scalar}
    (compact : HasCompactSupport v) (sv : ContDiff ℝ ∞ v)
    (data : ∀ x ∈ tsupport v, ContDiffAt ℝ ∞ A x ∧ (A x).IsSymm ∧
      ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ m x) :
    (∫ x, 2*symPart A q v x*skewPart b v x-2*m x*v x*symPart A q v x-bulk A b q m v x) = 0 := by
  let Z := boundaryFlux A b q m v
  have smooth : ContDiff ℝ ∞ Z := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases inside : x ∈ tsupport v
    · obtain ⟨hA,_,hb,hq,hm⟩ := data x inside
      exact (rellich_smooth hA hb hq hm sv.contDiffAt).1
    exact (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq (away inside).1
  have supp : HasCompactSupport Z := by
    apply HasCompactSupport.of_support_subset_isCompact compact
    intro x hx
    by_contra out
    exact hx (away out).1.self_of_nhds
  convert integral_div_zero smooth supp using 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases inside : x ∈ tsupport v
  · obtain ⟨hA,sym,hb,hq,hm⟩ := data x inside
    have eqn := rellich_density (hA.differentiableAt (by simp)) sym (hb.differentiableAt (by simp))
      ((div_smooth hb).differentiableAt (by simp)) (hq.differentiableAt (by simp))
      (hm.differentiableAt (by simp)) (sv.contDiffAt (x := x))
    dsimp [Z]
    linarith only [eqn]
  obtain ⟨z,s,t,e⟩ := away (A := A) (b := b) (q := q) (m := m) inside
  have dz := z.fderiv_eq (𝕜 := ℝ)
  simp [Z,div,fieldJet,Matrix.trace,Matrix.diag,dz,s.self_of_nhds,t.self_of_nhds,e.self_of_nhds]

private theorem integrate_near_test {v g : Scalar} (compact : HasCompactSupport v)
    (near : ∀ x ∈ tsupport v, ContinuousAt g x) (off : ∀ x ∉ tsupport v, g =ᶠ[𝓝 x] 0) :
    Integrable g := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ tsupport v
    · exact near x h
    exact continuousAt_const.congr (off x h).symm
  · apply HasCompactSupport.of_support_subset_isCompact compact
    intro x hx
    by_contra h
    exact hx (off x h).self_of_nhds

/-- Completing the real square with multiplier m retains one half of the
symmetric second-order energy and the entire skew energy. -/
theorem rellich_completed_square {A : V → Jet} {b : Field} {q m v : Scalar}
    (compact : HasCompactSupport v) (sv : ContDiff ℝ ∞ v)
    (data : ∀ x ∈ tsupport v, ContDiffAt ℝ ∞ A x ∧ (A x).IsSymm ∧
      ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ m x) :
    (∫ x, (symPart A q v x)^2/2 + (skewPart b v x)^2 + bulk A b q m v x-2*(m x*v x)^2) ≤
      ∫ x, (symPart A q v x+skewPart b v x)^2 := by
  let S := symPart A q v
  let T := skewPart b v
  let W := fun x => m x*v x
  let E := fun x => 2*S x*T x-2*W x*S x-bulk A b q m v x
  let L := fun x => (S x+T x)^2
  let X := fun x => (S x+2*W x)^2/2
  have z : (∫ x, E x) = 0 := by
    simpa only [E,S,T,W,mul_assoc] using rellich_integrated compact sv data
  have regular (x : V) (hx : x ∈ tsupport v) : ContinuousAt S x ∧ ContinuousAt T x ∧ ContinuousAt W x := by
    obtain ⟨hA,_,hb,hq,hm⟩ := data x hx
    have h := (rellich_smooth hA hb hq hm (sv.contDiffAt (x:=x))).2
    exact ⟨h.1.continuousAt,h.2.continuousAt, hm.continuousAt.mul sv.continuous.continuousAt⟩
  have van (x : V) (hx : x ∉ tsupport v) : S =ᶠ[𝓝 x] 0 ∧ T =ᶠ[𝓝 x] 0 ∧ W =ᶠ[𝓝 x] 0 := by
    have h := (away (A:=A) (b:=b) (q:=q) (m:=m) hx).2
    refine ⟨h.1,h.2.1,?_⟩
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [W,hy]
  have iL : Integrable L := by
    apply integrate_near_test compact
    · intro x hx
      obtain ⟨s,t,_⟩ := regular x hx
      exact (s.add t).pow 2
    · intro x hx
      obtain ⟨s,t,_⟩ := van x hx
      filter_upwards [s,t] with y zeroS zeroT
      simp [L,zeroS,zeroT]
  have iX : Integrable X := by
    apply integrate_near_test compact
    · intro x hx
      obtain ⟨s,_,w⟩ := regular x hx
      exact ((s.add (continuousAt_const.mul w)).pow 2).div_const _
    · intro x hx
      obtain ⟨s,_,w⟩ := van x hx
      filter_upwards [s,w] with y zeroS zeroW
      simp [X,zeroS,zeroW]
  have iE : Integrable E := by
    apply integrate_near_test compact
    · intro x hx
      obtain ⟨hA,sym,hb,hq,hm⟩ := data x hx
      have ii := (rellich_smooth hA hb hq hm (sv.contDiffAt (x:=x))).1
      have ha : E =ᶠ[𝓝 x] div (boundaryFlux A b q m v) := by
        apply Filter.Eventually.of_forall
        intro y
        by_cases h : y ∈ tsupport v
        · obtain ⟨Ay,symy,by',qy,my⟩ := data y h
          have iden := rellich_density (Ay.differentiableAt (by simp)) symy (by'.differentiableAt (by simp))
            ((div_smooth by').differentiableAt (by simp)) (qy.differentiableAt (by simp))
            (my.differentiableAt (by simp)) (sv.contDiffAt (x:=y))
          dsimp [E,W,S,T]
          linarith only [iden]
        obtain ⟨b0,s0,t0,e0⟩ := away (A:=A) (b:=b) (q:=q) (m:=m) h
        simp [E,W,S,T,div,fieldJet,Matrix.trace,Matrix.diag,b0.fderiv_eq (𝕜:=ℝ),
          s0.self_of_nhds,t0.self_of_nhds,e0.self_of_nhds]
      exact (div_smooth ii).continuousAt.congr ha.symm
    · intro x hx
      have h := away (A:=A) (b:=b) (q:=q) (m:=m) hx
      filter_upwards [h.2.1,h.2.2.1,h.2.2.2] with y s t e
      simp [E,S,T,s,t,e]
  calc
    _ = ∫ x, L x-X x-E x := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [L,X,E,W,S,T]; ring
    _ ≤ _ := by
      have iLX : Integrable (fun x => L x-X x) := iL.sub iX
      rw [integral_sub iLX iE,integral_sub iL iX,z,sub_zero]
      have h : 0 ≤ ∫ x, X x := integral_nonneg (fun x => by dsimp [X]; positivity)
      change (∫ x, L x)-(∫ x, X x) ≤ ∫ x, L x
      linarith

#print axioms rellich_completed_square
#print axioms rellich_density
#print axioms rellich_integrated
end QSR.TokamakRellich
