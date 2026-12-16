import RateDefs21

/-! A coordinate-free flux for the nonzero-pairing side. The identity
itself does not use the sign of the pairing. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TransverseFlux QSR.TokamakMeridionalObstruction
open QSR.GradedFront QSR.FrontCramer QSR.FrontCramer.Turn Filter Set Matrix
open scoped ContDiff Topology
set_option maxHeartbeats 1100000

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o : V}

def flux (B u : Target.Field) (p ψ : Scalar) (a o y : V) :=
  (pairing B u y * n B u p ψ a o y ^ 2) • fluxNormal ψ y +
    (strength B y * (D B p ψ y * k u ψ a o y ^ 2)) • u y

def divergence (Vf : Target.Field) (x : V) := (fieldJet Vf x).trace

theorem mul_rate {f g : Scalar} (X : Target.Field)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    act X (fun y => f y * g y) x = act X f x * g x + f x * act X g x := by
  unfold act
  rw [(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv]
  simp
  ring

theorem square_rate {f : Scalar} (X : Target.Field) (df : DifferentiableAt ℝ f x) :
    act X (fun y => f y ^ 2) x = 2 * f x * act X f x := by
  simp only [pow_two,mul_rate X df df]
  ring

theorem div_add {F G : Target.Field} (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  simp [divergence,fieldJet,Matrix.trace,Matrix.diag,fderiv_add hf hg,Finset.sum_add_distrib]

theorem div_smul {f : Scalar} {F : Target.Field}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => f y • F y) x = act F f x + f x * divergence F x :=
  QSR.VacuumRank.div_smul hf hF

theorem flux_normal (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (a o : V) :
    act (flux B u p ψ a o) ψ x = pairing B u x * n B u p ψ a o x ^ 2 := by
  have uv : fderiv ℝ ψ x (u x) = 0 := (interior_identities ho he hq ix).1
  simp only [act,flux,map_add,map_smul,show fderiv ℝ ψ x (fluxNormal ψ x) = 1 from first_normal_flux reg,uv,smul_eq_mul,
    mul_zero,mul_one,add_zero]

theorem energy_law {C H e d k D n nc nd ns uk un ud R : ℝ}
    (defn : n = D*k) (change : nd+un = ns)
    (tor : ud = -e*D^2) (norm : C*nd = H*uk+(nc+H*e)*d+R) :
    C * (2*n*un) / 2 + H * (ud*k^2 + D*(2*k*uk)) / 2 =
      n * (C*ns-(nc+H*e)*d-R) - H*e*n^2/2 := by
  rw [defn]
  linear_combination (D*k*C)*change - D*k*norm + (H*k^2/2)*tor

theorem div_law {C H e d S n nc dn dn2 dk2 ns R : ℝ}
    (split : d+n=S)
    (energy : C*dn2/2+H*dk2/2 = n*(C*ns-(nc+H*e)*d-R)-H*e*n^2/2) :
    nc*n^2 + C*dn2 + C*n^2*dn + H*dk2 =
      (C*dn+3*nc+H*e)*n^2 + 2*n*(C*ns-(nc+H*e)*S-R) := by
  linear_combination 2*energy - (2*n*(nc+H*e))*split

end QSR.DC.Rate
