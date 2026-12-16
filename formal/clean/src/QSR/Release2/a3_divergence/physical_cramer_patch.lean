import QSR.Release2.a3_divergence.physical_cramer

/-! Assemble the two real physical PDEs, then apply their checked differential
elimination to all three field components. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank
open QSR.Current QSR.RotationCurl QSR.TokamakScalarCommutator Matrix Filter Set
open scoped ContDiff Topology
open private lambda_smooth deriv_smooth from QSR.TokamakRegularInterface
open private paired_smooth covector_smooth from QSR.TokamakSecondOrderSystem
open private actual_bounds_on_patch from QSR.TokamakFourthOrderInequality
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer

theorem coefficient_smooth {Ω : Set V} {B u : Field} {p ψ l m : Scalar} (he : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {x : V} {P C : ℝ→ℝ} (pt : TokamakRegularProfileAt Ω B u p ψ P C x)
    (sl : ContDiffAt ℝ ∞ l x) (sm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞ (pressureWeight B ψ m P) x ∧ ContDiffAt ℝ ∞ (ratioWeight B ψ m P C) x ∧
    ContDiffAt ℝ ∞ (pressureRow B p ψ l m P) x ∧ ContDiffAt ℝ ∞ (ratioRow B p ψ l m P C) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure pt.mem)
  have sf := smoothAt_of_near qs.flux.smoothFlux (subset_closure pt.mem)
  have sh := (data_smooth sb).1
  have st := total_smooth he pt.mem
  have hp := positive_strength he pt.mem
  have r := Real.sqrt_pos.mpr hp
  have sr := sh.sqrt hp.ne'
  have sw : ContDiffAt ℝ ∞ (weight B m) x := sm.div sr r.ne'
  have db := (st.fderiv_right (m:=∞) (by simp)).clm_apply sb
  have row : ContDiffAt ℝ ∞ (fluxRow B p l m) x := by
    apply ContDiffAt.add
    · exact (contDiffAt_const.mul (sl.sub ((sm.mul db).div ((contDiffAt_const.mul sh).mul sr)
        (mul_ne_zero (mul_ne_zero two_ne_zero hp.ne') r.ne')))).smul (dotCLM.contDiff.contDiffAt.comp x sb)
    · exact sw.smul (st.fderiv_right (m:=∞) (by simp))
  have dp := (deriv_smooth pt.smoothP).comp x sf
  have dl := ((lambda_smooth pt.smoothP pt.smoothC hp.ne').fderiv_right (m:=∞) (by simp)).comp x (sf.prodMk sh)
  have lr : ContDiffAt ℝ ∞ (tokamakRegularLambdaFlux P C ψ B) x := dl.clm_apply contDiffAt_const
  have lh : ContDiffAt ℝ ∞ (tokamakRegularLambdaStrength P C ψ B) x := dl.clm_apply contDiffAt_const
  have comb : ContDiffAt ℝ ∞ (lambdaFactor B ψ P C) x := lr.sub ((contDiffAt_const.mul dp).mul lh)
  exact ⟨dp.mul sw,comb.mul sw,dp.smul row,((contDiffAt_const.mul lh).smul
    (dotCLM.contDiff.contDiffAt.comp x sb)).add (comb.smul row)⟩

def firstJetRow (B : Field) (p : Scalar) (α η : Scalar) (M N : V→V→L[ℝ]ℝ) :=
  tokamakLaplacianLower B (tokamakSystemScalar B α) (tokamakSystemVector B p α η)
    (tokamakSystemDivLower B p M) (tokamakSystemCurlLower B p M N)

/-- Actual original-field Cramer PDEs on an open set closed under taking
germs. No divergence, curl, Laplace or fourth-order row is assumed. -/
theorem original_patch {Ω O : Set V} {B u : Field} {p ψ l m : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {P C : ℝ→ℝ} (op : IsOpen O)
    (profile : ∀ x∈O,TokamakRegularProfileAt Ω B u p ψ P C x)
    (smoothL : ∀ x∈O,ContDiffAt ℝ ∞ l x) (smoothM : ∀ x∈O,ContDiffAt ℝ ∞ m x)
    (cramer : ∀ x∈O,CramerAt B p ψ l m x) :
    let α := pressureWeight B ψ m P
    let η := ratioWeight B ψ m P C
    let M := pressureRow B p ψ l m P
    let N := ratioRow B p ψ l m P C
    TokamakSecondOrderPatch O B p α η (firstJetRow B p α η M N) := by
  intro α η M N
  let D := tokamakSystemDivLower B p M
  let C₀ := tokamakSystemCurlLower B p M N
  let c := tokamakSystemScalar B α
  let W := tokamakSystemVector B p α η
  let E := firstJetRow B p α η M N
  have sub : O⊆Ω := fun y hy => (profile y hy).mem
  have coeff (y : V) (hy : y∈O) := coefficient_smooth he qs (profile y hy) (smoothL y hy) (smoothM y hy)
  have bg (y : V) (hy : y∈O) := tokamak_corrected_system_coefficients_smooth he (subset_closure (sub hy))
    (coeff y hy).1 (coeff y hy).2.1 (coeff y hy).2.2.1 (coeff y hy).2.2.2
  have sb (y : V) (hy : y∈O) := smoothAt_of_near he.smoothB (subset_closure (sub hy))
  have se (y : V) (hy : y∈O) : ContDiffAt ℝ ∞ E y := tokamak_laplacian_lower_smooth (sb y hy)
    (bg y hy).1 (bg y hy).2.1 (bg y hy).2.2.1 (bg y hy).2.2.2
  have cv (y : V) (hy : y∈O) := covector_smooth he (sub hy) (coeff y hy).1 (coeff y hy).2.1
  refine ⟨op,fun t y hy => (tokamak_physical_scalar_coefficients_smooth 1 (sb y hy) (cv y hy).1 t).contDiffWithinAt,
    fun i t y hy => (tokamak_physical_scalar_coefficients_smooth 0 (sb y hy) ((cv y hy).2 i) t).contDiffWithinAt,
    fun y hy => (se y hy).contDiffWithinAt,fun y hy => (paired_smooth (sb y hy) (se y hy)).contDiffWithinAt,
    fun y hy => (coeff y hy).1.contDiffWithinAt,?_⟩
  intro y hy a o
  let U := corrected (K a o) B p
  let s := scalarVariation (K a o) B p
  let v := grad (act B s) y
  let j : TokamakFirstJet := (U y,fderiv ℝ U y)
  have system (z : V) (hz : z∈O) :
      (fieldJet U z).trace=c z*act B s z+D z (U z) ∧
      current U z=act B s z • W z+C₀ z (U z) := by
    have zreg : ∀ᶠ w in 𝓝 z,TokamakRegularProfileAt Ω B u p ψ P C w :=
      Filter.mem_of_superset (op.mem_nhds hz) (fun w hw => profile w hw)
    have acts := eliminated_actions ho he qs zreg (cramer z hz) a o
    exact tokamak_corrected_system_at ho he (sub hz) a o acts.1 acts.2
  have main := (tokamak_physical_laplacian_at ho he (sub hy) a o (bg y hy).1 (bg y hy).2.1
    (bg y hy).2.2.1 (bg y hy).2.2.2 (Filter.mem_of_superset (op.mem_nhds hy) fun z hz => (system z hz).1)
    (Filter.mem_of_superset (op.mem_nhds hy) fun z hz => (system z hz).2)).1
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨su,ss,_⟩ := tokamak_corrected_regular he (subset_closure (sub hy)) a o
  have db := (sb y hy).differentiableAt (by simp)
  have pair : s =ᶠ[𝓝 y] fun z => 2*(B z ⬝ᵥ U z) :=
    Filter.mem_of_superset (ho.isOpen.mem_nhds (sub hy)) fun z hz => scalar_eq_dot he hz a o
  constructor
  · rw [tokamak_physical_scalar_operator 1 _ db (ss.of_le two),one_mul]
    have h := tokamak_contracted_scalar_equation he (sub hy) (su.of_le two) pair (α y) (η y) v (E y j) main
    change tokamakLaplacian s y + 2 * α y / strength B y * (grad (totalPressure p B) y ⬝ᵥ v) = _
    rw [h]
    simp only [tokamakPairedLower,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.apply_apply,smul_eq_mul]
    change _ = 2*((B y ⬝ᵥ E y j)+(tokamakLaplacian B y ⬝ᵥ U y)) +
      4 * ∑ i : Fin 3, (fderiv ℝ B y (basisVec i) ⬝ᵥ fderiv ℝ U y (basisVec i))
    ring
  · intro i
    rw [tokamak_physical_scalar_operator 0 _ db (ss.of_le two),zero_mul,zero_add]
    have same := congrFun main i
    change tokamakLaplacian U y i = (principalTerm _ _ v _ _ _ _) i + E y j i at same
    rw [same]
    congr 1
    change (tokamakSystemScalar B α y • v - v ×₃ tokamakSystemVector B p α η y) i =
      (tokamakSystemScalar B α y • v + tokamakSystemVector B p α η y ×₃ v) i
    rw [← cross_anticomm v (tokamakSystemVector B p α η y),sub_eq_add_neg]

theorem original_fourth_order_rows {Ω : Set V} {B u : Field} {p ψ l m : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (inside : x∈Ω) (reg : grad ψ x≠0)
    (smoothL : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ l y) (smoothM : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ m y)
    (cramer : ∀ᶠ y in 𝓝 x,CramerAt B p ψ l m y) :
    ∃ (P C : ℝ→ℝ) (O : Set V) (K : ℝ),(∀ y∈closure Ω,p y=P (ψ y)) ∧
      IsOpen O ∧ x∈O ∧ O⊆Ω ∧ 0<K ∧
      let α := pressureWeight B ψ m P
      let η := ratioWeight B ψ m P C
      let M := pressureRow B p ψ l m P
      let N := ratioRow B p ψ l m P C
      TokamakSecondOrderPatch O B p α η (firstJetRow B p α η M N) ∧
      ∀ y∈O,TokamakFourthOrderBounds B p α y K := by
  obtain ⟨P,pg,profiles⟩ := strongQS_regular_interface_profiles ho he qs
  obtain ⟨C,localP⟩ := profiles x inside reg
  obtain ⟨W,base,wo,xw⟩ := _root_.mem_nhds_iff.mp (localP.and (smoothL.and (smoothM.and cramer)))
  have sub : W⊆Ω := fun z hz => (base hz).1.mem
  have first := original_patch ho he qs wo (fun _ hz => (base hz).1) (fun _ hz => (base hz).2.1)
    (fun _ hz => (base hz).2.2.1) (fun _ hz => (base hz).2.2.2)
  obtain ⟨K,kp,point⟩ := actual_bounds_on_patch he sub first x xw
  obtain ⟨O,one,op,xo⟩ := _root_.mem_nhds_iff.mp point
  have sw : O⊆W := fun _ hz => (one hz).1
  have second := original_patch ho he qs op (fun _ hz => (base (sw hz)).1) (fun _ hz => (base (sw hz)).2.1)
    (fun _ hz => (base (sw hz)).2.2.1) (fun _ hz => (base (sw hz)).2.2.2)
  exact ⟨P,C,O,K,pg,op,xo,sw.trans sub,kp,second,fun _ hz => (one hz).2⟩

#print axioms original_patch
#print axioms original_fourth_order_rows
end QSR.FrontCramer
