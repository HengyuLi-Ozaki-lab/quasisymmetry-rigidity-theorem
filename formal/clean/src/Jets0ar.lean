import Motion0ar
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 240000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {d : Derivation ℂ K K} {N A L T J M x s : K}
variable (c : Moving d N A L T J M x s)
include c

theorem Moving.vel {X : K} (vx : X*quad T J x=N*(x+T)*s) :
    d X*quad T J x^2=M*vel1 N T J x ∧
    d (d X)*quad T J x^3=M*s*vel2 N T J x := by
  have u := congrArg (fun x => d x) vx
  dsimp only at u
  simp only [map_add,Derivation.leibniz,smul_eq_mul,c.v,c.dn,c.dt,c.dx,c.ds] at u
  have a : d X*quad T J x^2=M*vel1 N T J x := by
    unfold vel1 vel0
    linear_combination quad T J x*u - N*s*slope T x*vx +
      N^2*(quad T J x-(x+T)*slope T x)*c.sq
  refine ⟨a,?_⟩
  have q := congrArg (fun x => d x) a
  dsimp only at q
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,c.v,c.dm,c.dV] at q
  unfold vel2
  linear_combination quad T J x*q - 2*N*s*slope T x*a

theorem Moving.angle {X : K} (vx : X*quad T J x=tau0 N L A T J x) :
    d X*quad T J x^2=s*rot1 N L A T J x ∧
    d (d X)*quad T J x^3=M*rot2 N L A T J x := by
  have u := congrArg (fun x => d x) vx
  dsimp only at u
  simp only [Derivation.leibniz,smul_eq_mul,c.v,c.dT] at u
  have a : d X*quad T J x^2=s*rot1 N L A T J x := by
    unfold rot1
    linear_combination quad T J x*u - N*s*slope T x*vx
  refine ⟨a,?_⟩
  have q := congrArg (fun x => d x) a
  dsimp only at q
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,c.v,c.ds,c.dR] at q
  unfold rot2
  linear_combination quad T J x*q - 2*N*s*slope T x*a +
    N*(rotD N L A T J x*quad T J x-2*rot1 N L A T J x*slope T x)*c.sq

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
