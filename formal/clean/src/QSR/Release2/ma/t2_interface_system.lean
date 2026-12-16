import QSR.Release2.ma.t2_interface_laplacian
import QSR.Release2.ma.t2_interface_transport_jet
import QSR.Release2.ma.t2_interface_absorption

/-! One common regular patch for the actual elliptic/transport system;
both directions of the matching between zero germs of its unknowns and
the original two symmetry conditions. -/
noncomputable section
set_option autoImplicit false
namespace QSR.TokamakInterfaceWeight
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakScalarCommutator QSR.TokamakInterfaceLaplacian QSR.TokamakInterfaceTransportJet
open T1SecondOrderNorms Set Finset Matrix Filter
open scoped Topology ContDiff

private theorem flux_jet_squares (d : Scalar) (x : V) :
    squares (fun j => fluxJet j d) x=coordinateSquare 0 d x+coordinateSquare 1 d x := by
  rw [squares,Fintype.sum_option]
  change (d x)^2 + ∑ i,(cartesianPartial i d x)^2 =
    (d x)^2 + ∑ i, grad d x i*grad d x i
  simp [cartesianPartial,grad,pow_two]

private theorem same_if_flux_zero {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ}
    {x : V} (reg : TokamakRegularProfileAt Ω B u p ψ P C x)
    (X : Field) (dz : act X ψ x=0) : corrected X B p x=variation X B x := by
  have dp : act X p x=deriv P (ψ x)*act X ψ x :=
    DFunLike.congr_fun reg.dp (X x)
  simp [corrected,dp,dz]

/-- Exactly the same open zero germs detect physical rotational symmetry and
the seven unknowns of the PDE system. No magnetic field derivative of order
two is obtained merely from a pointwise zero of the flux defect. -/
theorem physical_zero_germ_iff {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) (a o : V) :
    let X := K a o
    let f := fun (i : Fin 3) y => corrected X B p y i
    let v := fun j => fluxJet j (act X ψ)
    (∀ᶠ y in 𝓝 z, variation X B y=0 ∧ act X ψ y=0) ↔
    ∀ᶠ y in 𝓝 z, (∀ i, f i y=0) ∧ (∀ j, v j y=0) := by
  intro X f v
  obtain ⟨P,_,profiles⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,reg⟩ := profiles z inside regular
  constructor
  · intro h
    have hδ : act X ψ =ᶠ[𝓝 z] 0 := h.mono fun _ w => w.2
    filter_upwards [h,hδ.fderiv (𝕜 := ℝ),reg] with x zero dd profile
    have hU := (same_if_flux_zero profile X zero.2).trans zero.1
    refine ⟨fun i => congrFun hU i,?_⟩
    intro j
    cases j with
    | none => exact zero.2
    | some i =>
      change fderiv ℝ (act X ψ) x (basisVec i)=0
      simp [dd]
  · intro h
    filter_upwards [h,reg] with x jets profile
    have dz : act X ψ x=0 := jets.2 none
    have u0 : corrected X B p x=0 := funext jets.1
    exact ⟨(same_if_flux_zero profile X dz).symm.trans u0,dz⟩

/-- The three Euclidean scalar Laplacians and the four scalar transports of
the true flux jet obey the two pointwise bounds on the very same regular
open patch, with one constant at least one. -/
theorem physical_regular_system {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) (a o : V) :
    let Z : Field := fun y => B y ×₃ grad (totalPressure p B) y
    let f := fun (i : Fin 3) y => corrected (K a o) B p y i
    let v := fun j => fluxJet j (act (K a o) ψ)
    ∃ (O : Set V) (H : ℝ), IsOpen O ∧ z∈O ∧ O⊆Ω ∧ 1≤H ∧ ContDiffOn ℝ ∞ Z O ∧
      (∀ i,ContDiffOn ℝ ∞ (f i) O) ∧ (∀ j,ContDiffOn ℝ ∞ (v j) O) ∧
      (∀ y∈O, grad ψ y≠0) ∧
      ∀ y∈O, squares (fun i => tokamakLaplacian (f i)) y≤H*lower f v y ∧
        squares (fun j => act Z (v j)) y≤H*upper f v y := by
  intro Z f v
  let d := act (K a o) ψ
  obtain ⟨A,L,oa,za,suba,lp,ell⟩ := regular_laplacian_coordinate_bound dom equ qs inside regular
  obtain ⟨D,M,od,zd,_,mp,tr⟩ := physical_flux_jet_coordinate_bound dom equ qs inside regular
  obtain ⟨P,_,profiles⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,reg⟩ := profiles z inside regular
  obtain ⟨R,prof,orr,zr⟩ := mem_nhds_iff.mp reg
  let O := A∩(D∩R)
  have op : IsOpen O := oa.inter (od.inter orr)
  have sub : O⊆Ω := fun _ hy => suba hy.1
  have sz (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ Z x := by
    have sb := smoothAt_of_near equ.smoothB (subset_closure (sub hx))
    have sp := smoothAt_of_near equ.smoothP (subset_closure (sub hx))
    have st : ContDiffAt ℝ ∞ (totalPressure p B) x := (sp.const_smul (2:ℝ)).add
      ((dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb)
    exact (crossCLM.contDiff.contDiffAt.comp x sb).clm_apply
      (coordGradient.contDiff.contDiffAt.comp x (st.fderiv_right (m := ∞) (by simp)))
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sd (x : V) (hx : x∈O) : ContDiffAt ℝ ∞ d x :=
    ((smoothAt_of_near qs.flux.smoothFlux (subset_closure (sub hx))).fderiv_right (m := ∞) (by simp)).clm_apply sk.contDiffAt
  refine ⟨O,1+3*L+4*M,op,⟨za,zd,zr⟩,sub,by linarith,fun x hx => (sz x hx).contDiffWithinAt,
    fun i x hx => (contDiffAt_pi.mp (tokamak_corrected_regular equ (subset_closure (sub hx)) a o).1 i).contDiffWithinAt,
    ?_,fun x hx => (show TokamakRegularProfileAt Ω B u p ψ P C x from prof hx.2.2).regular,?_⟩
  · intro j x hx
    cases j with
    | none => exact (sd x hx).contDiffWithinAt
    | some i => exact (((sd x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  intro y hy
  have lowEq : lower f v y=(∑ i, (coordinateSquare 0 (f i) y+coordinateSquare 1 (f i) y))+
      coordinateSquare 0 d y+coordinateSquare 1 d y := by
    rw [lower,layers,layers,Finset.sum_add_distrib,flux_jet_squares]
    ring
  have highEq : upper f v y=(∑ i, (coordinateSquare 0 (f i) y+coordinateSquare 1 (f i) y+
      coordinateSquare 2 (f i) y))+coordinateSquare 0 d y+coordinateSquare 1 d y := by
    simp only [upper,layers,Finset.sum_add_distrib]
    rw [flux_jet_squares]
    ring
  have e (i : Fin 3) : (tokamakLaplacian (f i) y)^2 ≤ L*lower f v y := by
    rw [lowEq]; exact ell y hy.1 a o i
  have g (j : Option (Fin 3)) : (act Z (v j) y)^2 ≤ M*upper f v y := by
    rw [highEq]; exact tr a o y hy.2.1 j
  have nnL : 0≤lower f v y := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (e 0)) lp
  have nnU : 0≤upper f v y := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (g none)) mp
  constructor
  · apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => e i).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact (le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (by linarith) nnL)
  · apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => g i).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    change 4*(M*upper f v y) ≤ _
    exact (le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (by linarith) nnU)

#print axioms physical_regular_system
#print axioms physical_zero_germ_iff
end QSR.TokamakInterfaceWeight
