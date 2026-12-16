import QSR.Release2.base.t1_second_order_norms
import QSR.Release2.base.t2_transverse_energy
import QSR.TokamakRegularInterface
import QSR.TokamakOperatorBound
import QSR.TokamakPhysicalLaplacian

/-! Transport of the full first Cartesian jet of the physical flux defect at
a regular flux interface, with distinct orders on the magnetic and flux jets. -/
noncomputable section
set_option autoImplicit false
namespace QSR.TokamakInterfaceTransportJet
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakScalarCommutator QSR.TokamakOperatorBound
open T1SecondOrderNorms QSR.TokamakHessianEnergy
open Filter Set Matrix Finset MeasureTheory QSR.TokamakTransverseEnergy
open scoped Topology ContDiff
open private value_form smoothD partialCongr mass_nonneg wordSmooth from QSR.TokamakOperatorBound
open private integrate_near_test from QSR.TokamakRellich
open private deriv_smooth from QSR.TokamakRegularInterface

private theorem direction_sum (X : Field) (f : Scalar) (x : V) :
    act X f x = ∑ j, X x j * cartesianPartial j f x := (eval_grad f x (X x)).symm

private def source (m n w : Fin 3 → Scalar) : Expression 3 := fun v x =>
  valueObservation m v x + ∑ j, n j x * cartesianPartial j (valueObservation w v) x

private theorem source_form {O : Set V} (op : IsOpen O) {m n w : Fin 3 → Scalar}
    (sm : ∀ j, ContDiffOn ℝ ∞ (m j) O) (sn : ∀ j, ContDiffOn ℝ ∞ (n j) O)
    (sw : ∀ j, ContDiffOn ℝ ∞ (w j) O) : Form O 1 (source m n w) :=
  (value_form m sm).raise.add (Form.finSum _ _ fun j _ =>
    Form.scale (n j) (sn j) ((value_form w sw).differentiate op j))

private def scalarJetTerm (l : Scalar) (Z : Field) (i : Fin 3) : Expression 1 := fun d x =>
  cartesianPartial i (fun y => l y*d 0 y) x -
  ∑ j, cartesianPartial i (fun y => Z y j) x * cartesianPartial j (d 0) x

private theorem scalar_jet_form {O : Set V} (op : IsOpen O) {l : Scalar} {Z : Field}
    (sl : ContDiffOn ℝ ∞ l O) (sz : ContDiffOn ℝ ∞ Z O) (i : Fin 3) :
    Form O 1 (scalarJetTerm l Z i) := by
  have first := ((Form.scale l sl (Form.atom (m := 1) (n := 0) 0 ())).differentiate op i)
  have second : Form O 1 (fun (d : Input 1) x => ∑ j, cartesianPartial i (fun y => Z y j) x*cartesianPartial j (d 0) x) :=
    Form.finSum _ _ fun j _ => Form.scale _ (smoothD op ((contDiffOn_pi.mp sz) j) i)
      (Form.atom (m := 1) (n := 1) 0 (.inr (j,())))
  exact (first.add (Form.scale (fun _ => -1) contDiffOn_const second)).agree fun _ _ _ _ => by simp [scalarJetTerm,wordDerivative,sub_eq_add_neg]

private theorem transport_derivative {O : Set V} (op : IsOpen O) {Z : Field} {δ l F : Scalar}
    (sz : ContDiffOn ℝ ∞ Z O) (sd : ContDiffOn ℝ ∞ δ O)
    (sl : ContDiffOn ℝ ∞ l O) (sf : ContDiffOn ℝ ∞ F O)
    (eqn : EqOn (act Z δ) (fun y => F y+l y*δ y) O) (i : Fin 3) {x : V} (hx : x∈O) :
    act Z (cartesianPartial i δ) x = cartesianPartial i F x+scalarJetTerm l Z i (fun _ => δ) x := by
  let E : Field := fun _ => basisVec i
  have nz := op.mem_nhds hx
  have comm := commutator (X := E) (B := Z) (f := δ) (differentiableAt_const _)
    ((sz.contDiffAt nz).differentiableAt (by simp)) ((sd.contDiffAt nz).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide))
  have swap : act (variation E Z) δ x = ∑ j, cartesianPartial i (fun y => Z y j) x * cartesianPartial j δ x := by
    rw [direction_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (· * _)
    have hh := ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x
      ((sz.contDiffAt nz).differentiableAt (by simp)).hasFDerivAt).fderiv
    simp only [variation,E, fderiv_const, ContinuousLinearMap.zero_apply,sub_zero,cartesianPartial]
    simpa using (DFunLike.congr_fun hh (basisVec i)).symm
  rw [swap] at comm
  change cartesianPartial i (act Z δ) x = _ + act Z (cartesianPartial i δ) x at comm
  rw [partialCongr op eqn i hx] at comm
  have d := ((sf.contDiffAt nz).differentiableAt (by simp)).hasFDerivAt.add
    (((sl.mul sd).contDiffAt nz).differentiableAt (by simp)).hasFDerivAt
  have dd := DFunLike.congr_fun d.fderiv (basisVec i)
  change fderiv ℝ (fun z => F z+l z*δ z) x (basisVec i) = _ at dd
  change fderiv ℝ (fun z => F z+l z*δ z) x (basisVec i) = _ at comm
  rw [dd,ContinuousLinearMap.add_apply] at comm
  dsimp only [scalarJetTerm,cartesianPartial] at comm ⊢
  linarith

private theorem regular_source {Ω O : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (op : IsOpen O) (profiles : ∀ x∈O, TokamakRegularProfileAt Ω B u p ψ P C x) :
    let T := totalPressure p B
    let Z : Field := fun x => B x ×₃ grad T x
    let g := act B T
    let w := fun (j : Fin 3) x => 2*B x j
    let m := fun (j : Fin 3) x => g x * u x j - C (ψ x) * grad T x j
    let n := fun (j : Fin 3) x => -(strength B x)*u x j
    let l := fun x => -deriv C (ψ x)*g x
    ContDiffOn ℝ ∞ Z O ∧ ContDiffOn ℝ ∞ l O ∧ Form O 1 (source m n w) ∧
    ∀ a o : V, let X := K a o; let δ := act X ψ; let U := corrected X B p
      SmoothInput O (fun k x => U x k) ∧ ContDiffOn ℝ ∞ δ O ∧
      EqOn (act Z δ) (fun x => source m n w (fun i y => U y i) x+l x*δ x) O := by
  intro T Z g w m n l
  have sub (x : V) (hx : x∈O) := (profiles x hx).mem
  have sb (x : V) (hx : x∈O) := smoothAt_of_near equ.smoothB (subset_closure (sub x hx))
  have su (x : V) (hx : x∈O) := smoothAt_of_near qs.smoothU (subset_closure (sub x hx))
  have sψ (x : V) (hx : x∈O) := smoothAt_of_near qs.flux.smoothFlux (subset_closure (sub x hx))
  have sh (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ (strength B) x :=
    (dotCLM.contDiff.contDiffAt.comp x (sb x hx)).clm_apply (sb x hx)
  have st (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ T x :=
    ((smoothAt_of_near equ.smoothP (subset_closure (sub x hx))).const_smul (2:ℝ)).add (sh x hx)
  have gr (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ (grad T) x :=
    coordGradient.contDiff.contDiffAt.comp x ((st x hx).fderiv_right (m := ∞) (by simp))
  have sg (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ g x :=
    ((st x hx).fderiv_right (m := ∞) (by simp)).clm_apply (sb x hx)
  refine ⟨fun x hx => ((crossCLM.contDiff.contDiffAt.comp x (sb x hx)).clm_apply (gr x hx)).contDiffWithinAt,
    fun x hx => ((((deriv_smooth (profiles x hx).smoothC).comp x (sψ x hx)).neg).mul (sg x hx)).contDiffWithinAt,
    source_form op ?_ ?_ ?_,?_⟩
  · intro i x hx
    exact (((sg x hx).mul (contDiffAt_pi.mp (su x hx) i)).sub
      (((profiles x hx).smoothC.comp x (sψ x hx)).mul (contDiffAt_pi.mp (gr x hx) i))).contDiffWithinAt
  · exact fun j x hx => ((sh x hx).neg.mul (contDiffAt_pi.mp (su x hx) j)).contDiffWithinAt
  · exact fun j x hx => (contDiffAt_const.mul (contDiffAt_pi.mp (sb x hx) j)).contDiffWithinAt
  intro a o X δ U
  have sx : ContDiff ℝ ∞ X := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun k x hx => (contDiffAt_pi.mp ((tokamak_corrected_regular equ (subset_closure (sub x hx)) a o).1) k).contDiffWithinAt,
    fun x hx => (((sψ x hx).fderiv_right (m := ∞) (by simp)).clm_apply sx.contDiffAt).contDiffWithinAt,?_⟩
  have eqs (x : V) (hx : x∈O) := tokamak_regular_transverse_transport dom equ qs
    (show ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y from
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => profiles y hy)) a o
  have obs : EqOn (act X T) (valueObservation w (fun j y => U y j)) O := by
    intro x hx
    rw [(eqs x hx).2.1]
    simp only [valueObservation,w,dotProduct,Finset.mul_sum,mul_assoc,U,X]
  intro x hx
  have iden := (eqs x hx).2.2
  change act Z δ x= -(strength B x)*act u (act X T) x+g x*(U x ⬝ᵥ u x)-
    C (ψ x)*act U T x-deriv C (ψ x)*g x*δ x at iden
  rw [iden,direction_sum u (act X T),direction_sum U T]
  simp_rw [partialCongr op obs _ hx]
  dsimp only [source,valueObservation,m,n,l]
  simp only [dotProduct,Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,cartesianPartial,grad,
    ← Finset.sum_mul]
  simp only [Fin.sum_univ_three]
  ring

/-- The four transported scalars, the value followed by its three Euclidean
coordinate derivatives. -/
def fluxJet : Option (Fin 3) → Scalar → Scalar
  | none => id
  | some i => cartesianPartial i

/-- A single local bound for all four transverse transport equations, for the
original input and every geometric rotation. On the right, no second derivative
of the flux defect occurs. The estimate also applies where P' or C vanishes. -/
theorem physical_flux_jet_bound {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) :
    let T := totalPressure p B
    let Z : Field := fun x => B x ×₃ grad T x
    ∃ (O : Set V) (M : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 0<M ∧
      ∀ a o : V, let X := K a o; let U := corrected X B p; let δ := act X ψ
        ∀ y∈O, ∀ i : Option (Fin 3),
          |act Z (fluxJet i δ) y| ≤ M*(jetMass 2 (fun k x => U x k) y +
            jetMass 1 (fun _ : Fin 1 => δ) y) := by
  intro T Z
  obtain ⟨P,_,atRegular⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,near⟩ := atRegular z inside regular
  obtain ⟨N,prof,op,zn⟩ := mem_nhds_iff.mp near
  have profiles (x : V) (hx : x∈N) : TokamakRegularProfileAt Ω B u p ψ P C x := prof hx
  let g := act B T
  let w := fun (j : Fin 3) x => 2*B x j
  let m := fun (j : Fin 3) x => g x * u x j - C (ψ x) * grad T x j
  let n := fun (j : Fin 3) x => -(strength B x)*u x j
  let l := fun x => -deriv C (ψ x)*g x
  let F := source m n w
  obtain ⟨sZ,sl,form,eqn⟩ := regular_source dom equ qs op profiles
  let G : Option (Fin 3) → Expression 3
    | none => F
    | some i => fun v => cartesianPartial i (F v)
  let H : Option (Fin 3) → Expression 1
    | none => fun v x => l x*v 0 x
    | some i => scalarJetTerm l Z i
  have gf (i) : Form N 2 (G i) := by
    cases i with
    | none => exact form.raise
    | some j => exact form.differentiate op j
  have hf (i) : Form N 1 (H i) := by
    cases i with
    | none => exact (Form.scale l sl (Form.atom (m := 1) (n := 0) 0 ())).raise
    | some j => exact scalar_jet_form op sl sZ j
  obtain ⟨A,ap,ma⟩ := family_local_bound op G gf z zn
  obtain ⟨D,dp,md⟩ := family_local_bound op H hf z zn
  obtain ⟨O,small,oo,zo⟩ := mem_nhds_iff.mp (ma.and md)
  refine ⟨O,A+D,oo,zo,fun x hx => (profiles x (small hx).1.1).mem,add_pos ap dp,?_⟩
  intro a o X U δ y hy i
  let v : Input 3 := fun j x => U x j
  let d : Input 1 := fun _ => δ
  obtain ⟨sv,sd,system⟩ := eqn a o
  have smooth_d : SmoothInput N d := fun _ => sd
  have marks := small hy
  have physical : act Z (fluxJet i δ) y = G i v y+H i d y := by
    cases i with
    | none => exact system marks.1.1
    | some j =>
      exact transport_derivative op sZ sd sl (form.smooth op v sv) system j marks.1.1
  rw [physical]
  have absLe := (abs_add_le _ _).trans (add_le_add (marks.1.2 i v sv) (marks.2.2 i d smooth_d))
  have ha := mul_nonneg ap.le (mass_nonneg 1 d y)
  have hd := mul_nonneg dp.le (mass_nonneg 2 v y)
  change _ ≤ (A+D)*(jetMass 2 v y+jetMass 1 d y)
  linarith only [absLe,ha,hd]


private theorem sum_word_sq_one (f : Scalar) (x : V) :
    (∑ w : Word 1,(wordDerivative 1 w f x)^2) = coordinateSquare 0 f x + coordinateSquare 1 f x := by
  change (∑ w : Unit ⊕ (Fin 3 × Unit), _) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [wordDerivative,coordinateSquare,dotProduct,grad,cartesianPartial,pow_two]

private theorem sum_word_sq_two (f : Scalar) (x : V) :
    (∑ w : Word 2,(wordDerivative 2 w f x)^2) =
      coordinateSquare 0 f x + coordinateSquare 1 f x + coordinateSquare 2 f x := by
  change (∑ w : Unit ⊕ (Fin 3 × (Unit ⊕ (Fin 3 × Unit))), _) = _
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_const_zero,Finset.sum_add_distrib]
  simp [wordDerivative,coordinateSquare,dotProduct,grad,second,cartesianPartial,pow_two,Fin.sum_univ_three]
  ring

private theorem jet_mass_square {m n : ℕ} (u : Input m) (x : V) :
    (jetMass n u x)^2 ≤ ((m : ℝ)*(Fintype.card (Word n) : ℝ))*
      ∑ i, ∑ w : Word n,(wordDerivative n w (u i) x)^2 := by
  let f := fun (q : Fin m × Word n) => |wordDerivative n q.2 (u q.1) x|
  have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=f)
  simpa [f,jetMass,Fintype.sum_prod_type,Fintype.card_prod] using cs

private theorem combine_squares {a b A d e : ℝ} (aa : a^2≤39*A) (bb : b^2≤4*(d+e)) :
    (a+b)^2≤78*(A+d+e) := by nlinarith only [aa,bb,sq_nonneg (a-b)]

/-- Squared coordinate version for direct summation with the scalar Laplace
estimate. No second flux derivative appears on the right. -/
theorem physical_flux_jet_coordinate_bound {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) :
    let Z : Field := fun x => B x ×₃ grad (totalPressure p B) x
    ∃ (O : Set V) (L : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 0<L ∧
      ∀ a o : V, let U := corrected (K a o) B p; let δ := act (K a o) ψ
        ∀ y∈O, ∀ i : Option (Fin 3),
          (act Z (fluxJet i δ) y)^2 ≤ L*((∑ k : Fin 3, (coordinateSquare 0 (fun w => U w k) y+
            coordinateSquare 1 (fun w => U w k) y+coordinateSquare 2 (fun w => U w k) y)) +
            coordinateSquare 0 δ y + coordinateSquare 1 δ y) := by
  intro Z
  obtain ⟨O,M,op,mem,sub,mp,est⟩ := physical_flux_jet_bound dom equ qs inside regular
  refine ⟨O,78*M^2,op,mem,sub,by positivity,?_⟩
  intro a o U δ x hx i
  let v : Input 3 := fun j y => U y j
  let d : Input 1 := fun _ => δ
  have ub := jet_mass_square (n:=2) v x
  have db := jet_mass_square (n:=1) d x
  have two : Fintype.card (Word 2)=13 := by decide
  have one : Fintype.card (Word 1)=4 := by decide
  simp only [two,sum_word_sq_two] at ub
  simp only [one,sum_word_sq_one,d,Fin.sum_univ_one] at db
  norm_num at ub db
  have point := est a o x hx i
  have sqpoint := pow_le_pow_left₀ (abs_nonneg _) point 2
  rw [sq_abs,mul_pow] at sqpoint
  have spec : (jetMass 2 v x+jetMass 1 d x)^2 ≤
      78*((∑ k : Fin 3, (coordinateSquare 0 (v k) x+coordinateSquare 1 (v k) x+coordinateSquare 2 (v k) x))+coordinateSquare 0 δ x+coordinateSquare 1 δ x) := by
    exact combine_squares ub db
  exact sqpoint.trans ((mul_le_mul_of_nonneg_left spec (sq_nonneg M)).trans_eq (by ring))

private theorem mass_continuousOn {N : Set V} (op : IsOpen N) {m : ℕ} {v : Input m}
    (hv : SmoothInput N v) (n : ℕ) : ContinuousOn (jetMass n v) N :=
  continuousOn_finset_sum _ fun i _ =>
    continuousOn_finset_sum _ fun w _ => ((wordSmooth op (hv i) n w).continuousOn).abs

/-- With any smooth transverse phase fixed, a common patch and constants work
for all four first-jet transports, all rotations, all compact cutoffs and all
large parameters. All derivatives in the integrals are physical. -/
theorem physical_weighted_flux_jet {Ω : Set V} {B u : Field} {p ψ φ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0)
    (phase : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y)
    (trans : act (fun y => B y ×₃ grad (totalPressure p B) y) φ z≠0) :
    let Z : Field := fun y => B y ×₃ grad (totalPressure p B) y
    ∃ (O : Set V) (k t M : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 0<k ∧ 0<t ∧ 0<M ∧
      ∀ (a o : V), let U := corrected (K a o) B p; let δ := act (K a o) ψ
        let J := fun y => jetMass 2 (fun i x => U x i) y + jetMass 1 (fun _ : Fin 1 => δ) y
        ∀ i : Option (Fin 3), let v := fluxJet i δ
          ∀ τ : ℝ, t≤τ → ∀ χ : Scalar, HasCompactSupport χ → ContDiff ℝ ∞ χ → tsupport χ⊆O →
            (τ*k)^2 * (∫ y, (Real.exp (τ*φ y)*(χ y*v y))^2) ≤
              ∫ y, (Real.exp (τ*φ y)*(|act Z χ y| * |v y| + |χ y| * (M*J y)))^2 := by
  intro Z
  obtain ⟨N,M,on,zn,sub,mp,bound⟩ := physical_flux_jet_bound dom equ qs inside regular
  have sz (x : V) (hx : x∈N) : ContDiffAt ℝ ∞ Z x := by
    have sb := smoothAt_of_near equ.smoothB (subset_closure (sub hx))
    have sp := smoothAt_of_near equ.smoothP (subset_closure (sub hx))
    have st : ContDiffAt ℝ ∞ (totalPressure p B) x := (sp.const_smul (2:ℝ)).add
      ((dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb)
    exact (crossCLM.contDiff.contDiffAt.comp x sb).clm_apply
      (coordGradient.contDiff.contDiffAt.comp x (st.fderiv_right (m := ∞) (by simp)))
  obtain ⟨V₀,subφ,ov,zv⟩ := mem_nhds_iff.mp phase
  have data : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ Z y ∧ ContDiffAt ℝ ∞ φ y ∧ ContinuousAt (fun _ : V => (0:ℝ)) y := by
    filter_upwards [on.mem_nhds zn,phase] with x hx hp
    exact ⟨sz x hx,hp,continuousAt_const⟩
  obtain ⟨W,k,t,ow,zw,kp,tp,carleman⟩ := transverse_transport_patch_ne data trans
  let O := W ∩ (N∩V₀)
  have op : IsOpen O := ow.inter (on.inter ov)
  refine ⟨O,k,t,M,op,⟨zw,zn,zv⟩,fun _ hx => sub hx.2.1,kp,tp,mp,?_⟩
  intro a o U δ J i v τ large χ cc sc supp
  have svU : SmoothInput N (fun i y => U y i) := fun i x hx =>
    (contDiffAt_pi.mp (tokamak_corrected_regular equ (subset_closure (sub hx)) a o).1 i).contDiffWithinAt
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sδ : ContDiffOn ℝ ∞ δ N := fun x hx =>
    (((smoothAt_of_near qs.flux.smoothFlux (subset_closure (sub hx))).fderiv_right (m := ∞) (by simp)).clm_apply sk.contDiffAt).contDiffWithinAt
  have sv : ContDiffOn ℝ ∞ v N := by
    cases i with
    | none => exact sδ
    | some j => exact smoothD on sδ j
  have sumCont : ContinuousOn J N := (mass_continuousOn on svU 2).add
    (mass_continuousOn (v := fun _ : Fin 1 => δ) on (fun _ => sδ) 1)
  let f : Scalar := fun x => χ x*v x
  have off {x : V} (hx : x∉tsupport χ) : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [f,hy]
  have sf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x∈tsupport χ
    · exact sc.contDiffAt.mul (sv.contDiffAt (on.mem_nhds (supp hx).2.1))
    exact contDiffAt_const.congr_of_eventuallyEq (off hx)
  have narrow : tsupport f⊆tsupport χ := fun _ hx => by
    by_contra nope
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off nope)) hx
  have coercive := fun (h : Scalar) (compact : HasCompactSupport h) (smooth : ContDiff ℝ ∞ h) (s : tsupport h⊆O) =>
    carleman τ large h compact smooth (fun x hx => (s hx).1)
  have weighted := physical_weighted_transport (fun x (hx : x∈O) => subφ hx.2.2) coercive
    (cc.mul_right (f' := v)) sf (narrow.trans supp)
  apply weighted.trans
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => sq_nonneg _
  · apply integrate_near_test cc
    · intro x hx
      have inN := (supp hx).2.1
      have se : ContinuousAt (fun y => Real.exp (τ*φ y)) x :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (show ContDiffAt ℝ ∞ φ x from subφ (supp hx).2.2).continuousAt)
      have dz : ContinuousAt (act Z χ) x := ((sc.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply (sz x inN)).continuousAt
      exact (se.mul ((dz.abs.mul (sv.continuousOn.continuousAt (on.mem_nhds inN)).abs).add
        (sc.continuous.continuousAt.abs.mul (continuousAt_const.mul (sumCont.continuousAt (on.mem_nhds inN)))))).pow 2
    · intro x hx
      have zχ := not_mem_tsupport_iff_eventuallyEq.mp hx
      filter_upwards [zχ,zχ.fderiv (𝕜 := ℝ)] with y hy hd
      simp [hy,act,hd]
  filter_upwards with x
  change (Real.exp (τ*φ x)*(act Z f x+0*f x))^2 ≤ _
  by_cases hx : x∈tsupport χ
  · have inN := (supp hx).2.1
    have pr := DFunLike.congr_fun (((sc.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt.mul
      ((sv.contDiffAt (on.mem_nhds inN)).differentiableAt (by simp)).hasFDerivAt).fderiv (Z x)
    have prod : act Z f x = χ x*act Z v x+v x*act Z χ x := by
      simpa only [act,f,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using pr
    have bb := bound a o x inN i
    have mag : |act Z f x| ≤ |act Z χ x| * |v x|+|χ x| * (M*J x) := by
      rw [prod]; apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]
      rw [add_comm,mul_comm |v x| |act Z χ x|]
      exact add_le_add_left (mul_le_mul_of_nonneg_left bb (abs_nonneg _)) _
    simp only [zero_mul,add_zero]
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans mag)).mpr mag |> (by simpa using ·)) (sq_nonneg _)
  · have zχ := not_mem_tsupport_iff_eventuallyEq.mp hx
    have zf := off hx
    simp [act,zχ.fderiv_eq (𝕜 := ℝ),zf.fderiv_eq (𝕜 := ℝ),zχ.self_of_nhds,zf.self_of_nhds]

#print axioms physical_flux_jet_coordinate_bound
#print axioms physical_flux_jet_bound
#print axioms physical_weighted_flux_jet
end QSR.TokamakInterfaceTransportJet
