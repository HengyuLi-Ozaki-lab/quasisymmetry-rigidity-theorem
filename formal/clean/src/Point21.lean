import Rate21
import Lie21
import Rotation21
import Flux21

/-! The nonlinear defect in the angular derivative of D is quadratic.
It contributes a multiple of n², without any division by the pairing. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TransverseFlux QSR.TokamakMeridionalObstruction
open QSR.GradedFront QSR.FrontCramer QSR.FrontCramer.Turn Filter Set Matrix
open scoped ContDiff Topology
set_option maxHeartbeats 1300000

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o : V}

def correction (B u : Target.Field) (p ψ : Scalar) (a o x : V) :=
  pairing B u x * dualB u ψ x (corrected (K a o) B p x) -
    u x ⬝ᵥ corrected (K a o) B p x

def drift (B u : Target.Field) (ψ : Scalar) (x : V) :=
  act (fluxNormal ψ) (pairing B u) x + strength B x * e u ψ x

def coefficient (B u : Target.Field) (ψ : Scalar) (x : V) :=
  pairing B u x * divergence (fluxNormal ψ) x + 3 * act (fluxNormal ψ) (pairing B u) x +
    strength B x * e u ψ x

def forcing (B u : Target.Field) (p ψ : Scalar) (a o x : V) :=
  pairing B u x * act (fluxNormal ψ) (S B p ψ a o) x -
    drift B u ψ x * S B p ψ a o x - correction B u p ψ a o x

variable (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0)

include ho he hq ix reg in
theorem normal_delta (a o : V) :
    pairing B u x * act (fluxNormal ψ) (δ ψ a o) x =
      strength B x * act u (k u ψ a o) x + drift B u ψ x * δ ψ a o x +
      correction B u p ψ a o x := by
  unfold drift correction δ
  rw [rotation_normal ho he hq ix reg a o,lie_dualB ho he hq ix reg a o]
  unfold k e
  ring

include ho he hq ix reg nz in
theorem normal_sum (a o : V) :
    act (fluxNormal ψ) (δ ψ a o) x + act (fluxNormal ψ) (n B u p ψ a o) x =
      act (fluxNormal ψ) (S B p ψ a o) x := by
  have h := (delta_n_near ho he hq ix reg nz a o).fderiv_eq (𝕜:=ℝ)
  have d := (δ_smooth hq ix a o).differentiableAt (by simp)
  have t := (n_smooth he hq ix reg nz a o).differentiableAt (by simp)
  unfold act
  rw [← h,fderiv_add d t]
  rfl

include ho he hq ix reg nz in
theorem energy (a o : V) :
    pairing B u x * act (fluxNormal ψ) (fun y => n B u p ψ a o y ^ 2) x / 2 +
      strength B x * act u (fun y => D B p ψ y * k u ψ a o y ^ 2) x / 2 =
    n B u p ψ a o x * (pairing B u x * act (fluxNormal ψ) (S B p ψ a o) x -
      drift B u ψ x * δ ψ a o x - correction B u p ψ a o x) -
        strength B x * e u ψ x * n B u p ψ a o x ^ 2 / 2 := by
  have dk := (k_smooth hq ix reg a o).differentiableAt (by simp)
  have dD := (D_smooth he hq ix reg nz).differentiableAt (by simp)
  have dn := (n_smooth he hq ix reg nz a o).differentiableAt (by simp)
  rw [square_rate _ dn,mul_rate _ dD (dk.pow 2),square_rate _ dk]
  exact energy_law rfl (normal_sum ho he hq ix reg nz a o)
    (uD ho he hq ix reg nz) (normal_delta ho he hq ix reg a o)

include he hq ix reg nz in
theorem flux_smooth (a o : V) : ContDiffAt ℝ ∞ (flux B u p ψ a o) x := by
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  have sb := smoothAt_of_near he.smoothB (subset_closure ix)
  have db := dotCLM.contDiff.contDiffAt.comp x sb
  exact (((db.clm_apply su).mul ((n_smooth he hq ix reg nz a o).pow 2)).smul
    (frame_smooth he hq ix reg).2).add (((db.clm_apply sb).mul
      ((D_smooth he hq ix reg nz).mul ((k_smooth hq ix reg a o).pow 2))).smul su)

include ho he hq ix reg nz in
theorem flux_div (a o : V) :
    divergence (flux B u p ψ a o) x = coefficient B u ψ x * n B u p ψ a o x ^ 2 +
      2 * n B u p ψ a o x * forcing B u p ψ a o x := by
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  have sb := smoothAt_of_near he.smoothB (subset_closure ix)
  have db := dotCLM.contDiff.contDiffAt.comp x sb
  have dc : DifferentiableAt ℝ (pairing B u) x :=
    (db.clm_apply su).differentiableAt (by simp)
  have dh : DifferentiableAt ℝ (strength B) x :=
    (db.clm_apply sb).differentiableAt (by simp)
  have du := su.differentiableAt (by simp)
  have dN := (frame_smooth he hq ix reg).2.differentiableAt (by simp)
  have d2 := ((n_smooth he hq ix reg nz a o).pow 2).differentiableAt (by simp)
  have dk := ((D_smooth he hq ix reg nz).mul
    ((k_smooth hq ix reg a o).pow 2)).differentiableAt (by simp)
  have uh : act u (strength B) x = 0 := (interior_identities ho he hq ix).2.2.1
  have vu : divergence u x = 0 := hq.divZero x ix
  unfold flux
  rw [div_add ((dc.mul d2).smul dN) ((dh.mul dk).smul du),
      div_smul (dc.mul d2) dN,div_smul (dh.mul dk) du,mul_rate _ dc d2,mul_rate _ dh dk,
      uh,vu,zero_mul,mul_zero,zero_add,add_zero]
  exact div_law (delta_n ho he hq ix reg nz a o) (energy ho he hq ix reg nz a o)

end QSR.DC.Rate
