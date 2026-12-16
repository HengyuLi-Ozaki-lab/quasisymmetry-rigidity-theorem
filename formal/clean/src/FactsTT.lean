import ActualTT
import Enhanced0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def dR (d : Vec) := evaluate (slots d) Slow0bc.rowR
noncomputable def dH (d : Vec) := evaluate (slots d) Slow0bc.rowThree
noncomputable def dJ (d : Vec) := evaluate (slots d) Slow0bc.rowSweep

structure Facts (σ : ℕ→F) : Prop where
  nz : basis σ≠0
  reduce : Input σ (compress PackT.Data.atom)
  W : ∀ n, PackT.Correct σ 0 (dW PackT.Data.atom n)
  R : ∀ n, PackT.Correct σ 0 (dR PackT.Data.atom n)
  H : ∀ n, PackT.Correct σ 0 (dH PackT.Data.atom n)
  J : ∀ n, PackT.Correct σ 0 (dJ PackT.Data.atom n)

variable {L w x t : ℕ→F} {X H l D M N J : F}

theorem facts (e : Slow0bc.Enhanced L w x t) (g : Labels L X H l D M N) :
    Facts (slot L w x t X H l D M N J) := by
  let σ := slot L w x t X H l D M N J
  have nz : basis σ ≠ 0 := mul_ne_zero e.nw e.nb
  have h := e.toLaws
  have u := base σ
  have c := symbols_ok h g u
  have a := placeW_ok h u
  have b := placeX_ok h u
  have d := placeT_ok h u
  have z := mass_ok h g
  have comp := compress_ok nz u z
  have main := evaluate_ok nz (mesh_ok nz c a b d)
  have W := flow_ok nz c a b d
  have R := main Slow0bc.rowR
  have H0 := main Slow0bc.rowThree
  have J0 := main Slow0bc.rowSweep
  rw [e.W] at W
  rw [e.R] at R
  rw [e.H3] at H0
  rw [e.sweep] at J0
  exact ⟨nz,comp,W,R,H0,J0⟩

noncomputable def measure (d : PackT.Data) (p q : Term55) : Bool :=
  zeroCheck ((run (compress PackT.Data.atom) p).plus ((run PackT.Data.atom q).mul d).neg)

theorem certify (f : Facts σ) {d : PackT.Data} {g k : Term55}
    (c : PackT.Correct σ 0 d)
    (e : measure d g k=true) : ev σ g=0 := by
  have h := (run_correct (τ:=σ) f.nz f.reduce g).plus
    (((run_correct (τ:=σ) f.nz (base σ) k).mul c).neg)
  rw [mul_zero,neg_zero,add_zero] at h
  exact zero_spec h f.nz e

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
