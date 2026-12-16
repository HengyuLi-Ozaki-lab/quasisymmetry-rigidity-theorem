import JumpW4h
import VerifySharpW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {τ σ : ℕ → K} {M : IntermediateField ℂ K} {A E r s x y : K}

theorem fourthM (p : Marked O A τ) : At O A 3 (fourth.eval τ) := by
  apply At.four (k:=2) p
  all_goals apply At.four (k:=1) p
  all_goals apply At.four (k:=0) p
  all_goals exact At.base p.mem _

theorem linM (p : Marked O A τ) (sq : τ 0^2 = -1) :
    At O A 1 (alpha.eval τ) ∧ At O A 1 (beta.eval τ) := by
  have a := exact_spec133 sq _ va
  have b := exact_spec133 sq _ vb
  rw [read_sub] at a b
  rw [sub_eq_zero.mp a,sub_eq_zero.mp b]
  constructor
  all_goals apply At.four (k:=0) p
  all_goals exact At.base p.mem _

theorem scaled (na : A ≠ 0) (ha : A/E ∈ O) (m : At O A 1 x) (v : At O A 3 y) :
    At O A 3 (x*y/E) := by
  unfold At at m
  rw [pow_one] at m
  rw [show x*y/E = x/A*(A/E)*y by field_simp [na]]
  exact v.mul (O.mul_mem _ _ m ha)

theorem orig {p t g z u v : K} (nt : t ≠ 0) (cg : Reduces O g (-1))
    (pp : p/A ∈ O) (um : u/A^2 ∈ O) (vm : v/A^2 ∈ O)
    (ux : p*x=t*u) (vz : p*z=t*v) :
    At O A 3 (p*(p*(x*((160:ℤ):K)+z*((64:ℤ):K)))/(t*g^2)) := by
  have ng := cg.nonzero (neg_ne_zero.mpr one_ne_zero)
  have m : At O A 2 (u*((160:ℤ):K)+v*((64:ℤ):K)) :=
    ((show At O A 2 u from um).right (intCast_mem O.toSubring 160)).add
      ((show At O A 2 v from vm).right (intCast_mem O.toSubring 64))
  rw [mul_add,←mul_assoc p x,←mul_assoc p z,ux,vz, mul_assoc t,mul_assoc t,← mul_add,← mul_assoc,
    mul_comm p t, mul_assoc t, mul_div_mul_left _ _ nt, div_eq_mul_inv]
  exact (m.step pp).right (as_member ((cg.pow 2).inv (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))

end Face4h
end QSR.Integration.Ord.AxisField.Lower

