import QSR.Release2.ma.t2_interface_system

/-! For the magnetic field itself, the entire first flux-defect jet has a
transport bound. No division by a strength derivative or a flux-profile
derivative is required. -/
noncomputable section
set_option autoImplicit false
namespace QSR.MagneticCrossing
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakScalarCommutator QSR.TokamakOperatorBound QSR.TokamakInterfaceTransportJet
open QSR.TokamakInterfaceWeight T1SecondOrderNorms Filter Set Matrix Finset
open scoped Topology ContDiff
open private value_form mass_nonneg from QSR.TokamakOperatorBound
open private transport_derivative scalar_jet_form scalarJetTerm jet_mass_square
  sum_word_sq_one sum_word_sq_two combine_squares from QSR.Release2.ma.t2_interface_transport_jet
open private flux_jet_squares from QSR.Release2.ma.t2_interface_system

/-- Exact transport identity along the input magnetic field, at every interior
point and for every rotation. -/
theorem flux_defect_along_B {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {x : V} (mem : x∈Ω) (a c : V) :
    act B (act (K a c) ψ) x = -(corrected (K a c) B p x ⬝ᵥ grad ψ x) := by
  let X := K a c
  have bt : act B ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [dom.isOpen.mem_nhds mem] with y hy
    exact (eval_grad ψ y (B y)).symm.trans (qs.flux.fieldTangent y hy)
  have xt : act X (act B ψ) x=0 := by simp [act,bt.fderiv_eq (𝕜:=ℝ)]
  have sb := smoothAt_of_near equ.smoothB (subset_closure mem)
  have sψ := smoothAt_of_near qs.flux.smoothFlux (subset_closure mem)
  have sk : ContDiff ℝ ∞ X := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have h := commutator (sk.contDiffAt.differentiableAt (by simp)) (sb.differentiableAt (by simp))
    (sψ.of_le (show (2:WithTop ℕ∞) ≤ ∞ by decide))
  have val : corrected X B p x ⬝ᵥ grad ψ x = act (variation X B) ψ x := by
    rw [corrected,add_dotProduct,smul_dotProduct,qs.flux.fieldTangent x mem,smul_zero,add_zero,eval_grad]; rfl
  change act X (act B ψ) x=act (variation X B) ψ x+act B (act X ψ) x at h
  rw [xt,← val] at h
  change act B (act X ψ) x = _
  linarith only [h]

/-- All four B-transported components are controlled by lower jets of the
original fields' defects on one open patch. -/
theorem magnetic_transport_bound {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) :
    ∃ (O : Set V) (M : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 0<M ∧
      ∀ a c : V, let U := corrected (K a c) B p; let δ := act (K a c) ψ
        ∀ y∈O, ∀ i : Option (Fin 3),
          |act B (fluxJet i δ) y| ≤ M*(jetMass 2 (fun k x => U x k) y +
            jetMass 1 (fun _ : Fin 1 => δ) y) := by
  let m := fun (j : Fin 3) x => -(grad ψ x j)
  let F := valueObservation m
  let l : Scalar := fun _ => 0
  have sl : ContDiffOn ℝ ∞ l Ω := contDiffOn_const
  have sb : ContDiffOn ℝ ∞ B Ω := fun x hx =>
    (smoothAt_of_near equ.smoothB (subset_closure hx)).contDiffWithinAt
  have sm (j : Fin 3) : ContDiffOn ℝ ∞ (m j) Ω := fun x hx => by
    have s := smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)
    have g : ContDiffAt ℝ ∞ (grad ψ) x := coordGradient.contDiff.contDiffAt.comp x (s.fderiv_right (m:=∞) (by simp))
    exact (contDiffAt_pi.mp g j).neg.contDiffWithinAt
  have form : Form Ω 0 F := value_form m sm
  let G : Option (Fin 3) → Expression 3
    | none => F
    | some j => fun v => cartesianPartial j (F v)
  let H : Option (Fin 3) → Expression 1
    | none => fun v x => l x*v 0 x
    | some j => scalarJetTerm l B j
  have gf (i) : Form Ω 2 (G i) := by
    cases i with
    | none => exact form.raise.raise
    | some j => exact (form.differentiate dom.isOpen j).raise
  have hf (i) : Form Ω 1 (H i) := by
    cases i with
    | none => exact (Form.scale l sl (Form.atom (m:=1) (n:=0) 0 ())).raise
    | some j => exact scalar_jet_form dom.isOpen sl sb j
  obtain ⟨A,ap,ma⟩ := family_local_bound dom.isOpen G gf z inside
  obtain ⟨D,dp,md⟩ := family_local_bound dom.isOpen H hf z inside
  obtain ⟨O,small,oo,zo⟩ := mem_nhds_iff.mp (ma.and md)
  refine ⟨O,A+D,oo,zo,fun x hx => (small hx).1.1,add_pos ap dp,?_⟩
  intro a c U δ y hy i
  let v : Input 3 := fun j x => U x j
  let d : Input 1 := fun _ => δ
  have sv : SmoothInput Ω v := fun j x hx =>
    (contDiffAt_pi.mp (tokamak_corrected_regular equ (subset_closure hx) a c).1 j).contDiffWithinAt
  have sk : ContDiff ℝ ∞ (K a c) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sd : ContDiffOn ℝ ∞ δ Ω := fun x hx =>
    (((smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)).fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).contDiffWithinAt
  have system : EqOn (act B δ) (fun x => F v x+l x*δ x) Ω := by
    intro x hx
    have h := flux_defect_along_B dom equ qs hx a c
    change act B δ x = _ at h
    rw [h]
    simp [F,v,m,l,valueObservation,dotProduct,U,Fin.sum_univ_three]
    ring
  have marks := small hy
  have physical : act B (fluxJet i δ) y = G i v y+H i d y := by
    cases i with
    | none => exact system marks.1.1
    | some j => exact transport_derivative dom.isOpen sb sd sl (form.smooth dom.isOpen v sv) system j marks.1.1
  rw [physical]
  have absLe := (abs_add_le _ _).trans (add_le_add (marks.1.2 i v sv) (marks.2.2 i d (fun _ => sd)))
  have ha := mul_nonneg ap.le (mass_nonneg 1 d y)
  have hd := mul_nonneg dp.le (mass_nonneg 2 v y)
  change _ ≤ (A+D)*(jetMass 2 v y+jetMass 1 d y)
  linarith only [absLe,ha,hd]

/-- Squared bound in precisely the norm used for common-weight absorption. -/
theorem magnetic_transport_squares {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (inside : z∈Ω) :
    ∃ (O : Set V) (L : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 0<L ∧
      ∀ a c : V, let f := fun (i : Fin 3) y => corrected (K a c) B p y i
        let δ := act (K a c) ψ; let v := fun i => fluxJet i δ
        ∀ y∈O, squares (fun i => act B (v i)) y ≤ L*upper f v y := by
  obtain ⟨O,M,op,mem,sub,mp,est⟩ := magnetic_transport_bound dom equ qs inside
  refine ⟨O,4*(78*M^2),op,mem,sub,by positivity,?_⟩
  intro a c f δ v x hx
  let d : Input 1 := fun _ => δ
  have ub := jet_mass_square (n:=2) f x
  have db := jet_mass_square (n:=1) d x
  have two : Fintype.card (Word 2)=13 := by decide
  have one : Fintype.card (Word 1)=4 := by decide
  simp only [two,sum_word_sq_two] at ub
  simp only [one,sum_word_sq_one,d,Fin.sum_univ_one] at db
  norm_num at ub db
  have spec : (jetMass 2 f x+jetMass 1 d x)^2 ≤ 78*upper f v x := by
    simp only [upper,layers,Finset.sum_add_distrib]
    rw [flux_jet_squares]
    convert combine_squares ub db using 1
    simp [Finset.sum_add_distrib,add_assoc]
  have each (i : Option (Fin 3)) : (act B (v i) x)^2≤(78*M^2)*upper f v x := by
    have point := pow_le_pow_left₀ (abs_nonneg _) (est a c x hx i) 2
    rw [sq_abs,mul_pow] at point
    exact point.trans ((mul_le_mul_of_nonneg_left spec (sq_nonneg M)).trans_eq (by ring))
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change 4*((78*M^2)*upper f v x)≤_
  exact (mul_assoc _ _ _).symm.le

#print axioms flux_defect_along_B
#print axioms magnetic_transport_bound
#print axioms magnetic_transport_squares
end QSR.MagneticCrossing
