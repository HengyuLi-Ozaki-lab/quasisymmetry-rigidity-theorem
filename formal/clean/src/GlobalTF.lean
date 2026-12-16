import RegularTF
import FinishGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB
variable {w x t : ℂ} {r : Remaining}


theorem unitMass (r : Remaining) (rows : FieldRows h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (xi : Bound0y.tag m r= -31/2) (co : ConstantsIn O)
    {κ : ResidueField O} (ik : Reduces O (k h) κ) (nz : κ ≠ 0) :
    mass h∈O := by
  by_contra out
  obtain ⟨g,gen⟩ := generator h closed
  have p := ShearGb.unit_clock gen rank r rows co out ik nz
  obtain ⟨i,ι,f⟩ := ShearGd.origin r rows p
  obtain ⟨v,hv,_,_,e,eq⟩ := ShearGd.endpoint r rows f
  change Bound0y.tag m r=74/19 at e
  linarith

theorem real (h : Ready u m) (r : Remaining) :
    conjugateK (δ (U₀ h)+2*mass h-U₀ h^2/turn (chi m r)) =
    δ (U₀ h)+2*mass h-U₀ h^2/turn (chi m r) := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rw := (realCoords0h h).2
  have ct : conjugateK (turn (chi m r))=turn (chi m r) := by
    simp only [turn,chi,conjugateK_constant,map_div₀,map_mul,map_pow,map_neg,
      map_ofNat,Complex.conj_ofReal]
  simp only [map_sub,map_add,map_pow,map_div₀,map_mul,conjugateK_delta,ct,
    map_ofNat,U₀,mass,rk,rw]

theorem global_of_finite (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (e : ∃ O, JointPoleW0l h O)
    (ib : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → δ (U₀ h)∈O ∧ mass h∈O) :
    ∃ c : ℝ, δ (U₀ h)+2*mass h-U₀ h^2/turn (chi m r) = realInclusion c := by
  obtain ⟨xi,nf,p⟩ := CommonTE.allWeak r rows ends modes e
  apply Spectrum0x.real_of_regular (real h r)
  intro O co
  by_cases ik : k h∈O
  · have c : (turn (chi m r))⁻¹∈O := by
      rw [turn,←map_inv₀]
      exact co _
    have two : (2:K) ∈ O := by
      simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
    obtain ⟨iu,iy⟩ := ib O co ik
    rw [div_eq_mul_inv]
    exact O.toSubring.sub_mem (O.toSubring.add_mem iu (O.toSubring.mul_mem two iy))
      (O.toSubring.mul_mem (O.toSubring.pow_mem (O.toSubring.pow_mem ik 2) 2) c)
  exact regular r rows co xi nf (p O co ik)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
