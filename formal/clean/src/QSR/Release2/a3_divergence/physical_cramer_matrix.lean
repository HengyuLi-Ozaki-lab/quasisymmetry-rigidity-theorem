import QSR.Release2.a3_divergence.physical_cramer_patch
import QSR.Release2.a3_divergence.physical_dilation
import QSR.TokamakOuterResidual
import QSR.TokamakPrincipalMatrix

/-! Actual Cartesian product rows for global smooth representatives of an original-field germ. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank
open QSR.TokamakScalarCommutator QSR.TokamakOperatorBound QSR.ProductPhase QSR.Divergence
open QSR.FrontCarleman QSR.FrontCarleman.Smooth Matrix Filter Set
open scoped ContDiff Topology
open private partial_germ word_germ from QSR.TokamakOuterResidual
open private componentTrace_correct componentTrace from QSR.TokamakFourthOrderInequality
open private extend_germ from QSR.Release2.a3_product.physical_tag
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer

theorem rank_entry (B : Field) (p ψ m : Scalar) (P : ℝ→ℝ) (d : Smooth) (e g : Components) (y : V)
    (dd : d y=multiplier B ψ m P y) (ee : vector e y=unitField B y)
    (gg : vector g y=grad (totalPressure p B) y) (i j : Fin 3) :
    rankMatrix d e g i j y=tokamakPrincipalMatrix B p (pressureWeight B ψ m P) y i j := by
  have ue (k : Fin 3) : e k y= B y k/Real.sqrt (strength B y) := congrFun ee k
  have ug (k : Fin 3) : g k y=grad (totalPressure p B) y k := congrFun gg k
  simp only [rankMatrix,add_val,mul_val,cn_val,dd,ue,ug,tokamakPrincipalMatrix,of_apply,
    multiplier,pressureWeight,weight,div_eq_mul_inv]
  ring

theorem hessian_rank_action (B : Field) (p ψ m : Scalar) (P : ℝ→ℝ) (d : Smooth) (e g : Components) (y : V)
    (dd : d y=multiplier B ψ m P y) (ee : vector e y=unitField B y)
    (gg : vector g y=grad (totalPressure p B) y) (f : Smooth) :
    hessianOperator (rankMatrix d e g) f y=
      tokamakPrincipalAction (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p (pressureWeight B ψ m P))) f y := by
  simp only [hessianOperator,total_val,mul_val,rank_entry B p ψ m P d e g y dd ee gg]
  exact tokamak_principal_second_sum B p _ (f.regular.contDiffAt.of_le (by
    exact WithTop.coe_le_coe.mpr le_top))

private theorem lap_germ {Ω : Set V} {B : Field} {p : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p)
    {y : V} (hy : y∈Ω) (a o : V) (i : Fin 3) (f : Smooth)
    (rep : f.value =ᶠ[𝓝 y] fun z => corrected (K a o) B p z i) :
    (lap f).value =ᶠ[𝓝 y] fun z => tokamakLaplacian (corrected (K a o) B p) z i := by
  let U := corrected (K a o) B p
  have component := (componentTrace_correct ho.isOpen
    (fun z hz => (tokamak_corrected_regular he (subset_closure hz) a o).1) i).eventuallyEq_of_mem (ho.isOpen.mem_nhds hy)
  have derivatives := eventually_all.mpr (fun j : Fin 3 => partial_germ (partial_germ rep j) j)
  filter_upwards [component,derivatives] with z hz dz
  rw [hz]
  simp only [lap,total_val,componentTrace]
  exact Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => dz j

theorem physical_principal_row {Ω : Set V} {B : Field} {p ψ m : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p)
    {P : ℝ→ℝ} (d : Smooth) (e g U : Components) {y : V} (hy : y∈Ω) {c : ℝ}
    (bound : TokamakFourthOrderBounds B p (pressureWeight B ψ m P) y c)
    (dd : d y=multiplier B ψ m P y) (ee : vector e y=unitField B y)
    (gg : vector g y=grad (totalPressure p B) y) (a o : V)
    (rep : ∀ i,(U i).value =ᶠ[𝓝 y] fun z => corrected (K a o) B p z i) (i : Fin 3) :
    |hessianOperator (rankMatrix d e g) (lap (U i)) y| ≤ c*jetMass 3 (fun k => (U k).value) y := by
  rw [hessian_rank_action B p ψ m P d e g y dd ee gg]
  let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p (pressureWeight B ψ m P))
  let W := corrected (K a o) B p
  have lp := lap_germ ho he hy a o i _ (rep i)
  have op : tokamakPrincipalAction L (lap (U i)) y=tokamakPrincipalAction L (fun z => tokamakLaplacian W z i) y :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (_ * ·) (partial_germ (partial_germ lp k) j).self_of_nhds
  have mass : jetMass 3 (fun k => (U k).value) y=jetMass 3 (fun k z=> W z k) y :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => congrArg abs (word_germ (rep k) 3 w).self_of_nhds
  rw [mass]
  exact op ▸ (bound a o i).2

private theorem square_word_sum (f : Smooth) (x : V) :
    (∑ w : Word 3,(wordDerivative 3 w f x)^2)=square f x+gradSq f x+hessSq f x+thirdSq f x := by
  simp only [Word,Fintype.sum_sum_type,Fintype.sum_prod_type,wordDerivative,Finset.univ_unique,
    Finset.sum_singleton,Finset.sum_add_distrib,square,mul_val,gradSq,gradProd,hessSq,thirdSq,total_val]
  simp only [Fin.sum_univ_three,D, pow_two,cartesianPartial]
  ring

theorem jet_mass_sq (U : Components) (x : V) :
    (jetMass 3 (fun k => (U k).value) x)^2 ≤ 120*pointMass3 U x := by
  let w (v : Fin 3 × Word 3) := |wordDerivative 3 v.2 (U v.1) x|
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ (α:=Fin 3 × Word 3)) (fun _ => 1) w
  have card : Fintype.card (Fin 3 × Word 3)=120 := by simp [Word]
  simpa only [w,one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card,Nat.cast_ofNat,
    Fintype.sum_prod_type,sq_abs,square_word_sum,jetMass,pointMass3] using h

private theorem smooth_factor_germs {Ω : Set V} {B : Field} {p ψ m : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0) {P : ℝ→ℝ}
    (pg : ∀ z∈closure Ω,p z=P (ψ z)) (sm : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ m z) :
    ∃ (d : Smooth) (e g : Components), d.value =ᶠ[𝓝 x] multiplier B ψ m P ∧
      vector e =ᶠ[𝓝 x] unitField B ∧ vector g =ᶠ[𝓝 x] grad (totalPressure p B) := by
  have sf (z : V) (hz : z∈Ω) := smoothAt_of_near flux.smoothFlux (subset_closure hz)
  have sb (z : V) (hz : z∈Ω) := smoothAt_of_near he.smoothB (subset_closure hz)
  have sh (z : V) (hz : z∈Ω) := (data_smooth (sb z hz)).1
  have df : fderiv ℝ ψ x≠0 := fun h => reg (funext fun i => by simp [grad,h])
  have reg' := ((sf x hx).fderiv_right (m:=0) (by simp)).continuousAt.eventually_ne df
  obtain ⟨d,dd⟩ := extend_germ (f:=multiplier B ψ m P) (y:=x) (by
    filter_upwards [sm,ho.isOpen.mem_nhds hx,reg'] with z hm hz nz
    have pd := (regular_pressure_profile ho he flux hz pg nz).1
    have dp : ContDiffAt ℝ ∞ (deriv P) (ψ z) := (pd.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ((dp.comp z (sf z hz)).mul hm).div (sh z hz) (positive_strength he hz).ne')
  have ue (i : Fin 3) : ∃ E : Smooth,E.value =ᶠ[𝓝 x] fun z => unitField B z i := by
    apply extend_germ
    filter_upwards [ho.isOpen.mem_nhds hx] with z hz
    have pos := positive_strength he hz
    exact (contDiffAt_pi.mp (sb z hz) i).div ((sh z hz).sqrt pos.ne') (Real.sqrt_pos.mpr pos).ne'
  have ug (i : Fin 3) : ∃ G : Smooth,G.value =ᶠ[𝓝 x] fun z => grad (totalPressure p B) z i := by
    apply extend_germ
    filter_upwards [ho.isOpen.mem_nhds hx] with z hz
    exact ((total_smooth he hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  choose e ee using ue
  choose g gg using ug
  exact ⟨d,e,g,dd,(eventually_all.mpr ee).mono fun _ h => funext h,(eventually_all.mpr gg).mono fun _ h => funext h⟩

/-- Original coframe and smooth input, with the closed-domain pressure supplied
by the equilibrium. The four squared jet orders and all three product
residuals use one common set of actual smooth representatives. -/
theorem original_cramer_product_system {Ω : Set V} {B u : Field} {p ψ l m : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (inside : x∈Ω) (reg : grad ψ x≠0)
    (smoothL : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ l y) (smoothM : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ m y)
    (cramer : ∀ᶠ y in 𝓝 x,CramerAt B p ψ l m y) (a o : V) :
    ∃ (P : ℝ→ℝ) (d : Smooth) (e g U : Components) (H : ℝ),(∀ z∈closure Ω,p z=P (ψ z)) ∧ 0<H ∧
      d.value =ᶠ[𝓝 x] multiplier B ψ m P ∧ vector e =ᶠ[𝓝 x] unitField B ∧
      vector g =ᶠ[𝓝 x] grad (totalPressure p B) ∧
      (∀ i,(U i).value =ᶠ[𝓝 x] fun z => corrected (K a o) B p z i) ∧
      (∀ᶠ z in 𝓝 x,pointProduct3 (rankMatrix d e g) U z≤H*pointMass3 U z) := by
  obtain ⟨P,C,O,c,pg,op,xo,sub,cp,_,bounds⟩ := original_fourth_order_rows ho he qs inside reg smoothL smoothM cramer
  obtain ⟨d,e,g,dd,ee,gg⟩ := smooth_factor_germs ho he qs.flux inside reg pg smoothM
  have reps (i : Fin 3) : ∃ f : Smooth, f.value =ᶠ[𝓝 x] fun z => corrected (K a o) B p z i := by
    apply extend_germ
    filter_upwards [ho.isOpen.mem_nhds inside] with z hz
    exact contDiffAt_pi.mp (tokamak_corrected_regular he (subset_closure hz) a o).1 i
  choose U rep using reps
  refine ⟨P,d,e,g,U,360*c^2,pg,by positivity,dd,ee,gg,rep,?_⟩
  filter_upwards [op.mem_nhds xo,dd,ee,gg,eventually_all.mpr (fun i => (rep i).eventuallyEq_nhds)] with z hz hd hee hgg repr
  have each (i : Fin 3) := physical_principal_row ho he d e g U (sub hz) (bounds z hz) hd hee hgg a o repr i
  have one (i : Fin 3) : (hessianOperator (rankMatrix d e g) (lap (U i)) z)^2 ≤ c^2*(120*pointMass3 U z) := by
    have row := each i
    have h := sq_le_sq' ((abs_le.mp row).1) ((abs_le.mp row).2)
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (jet_mass_sq U z) (sq_nonneg c))
  simp only [pointProduct3,Fin.sum_univ_three]
  linarith only [one 0,one 1,one 2]

#print axioms rank_entry
#print axioms hessian_rank_action
#print axioms physical_principal_row
#print axioms jet_mass_sq
#print axioms original_cramer_product_system
end QSR.FrontCramer
