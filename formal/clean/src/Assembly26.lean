import Face26
import Reflection26

/-! A valuative certificate for the finite-fiber step. All scaled row
identities are premises. Nothing here assumes a discrete or analytic place. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {V : ValuationSubring F}

def Fiber.Residuals (EV : ∀ x ∈ layer d k j 1, x ∈ V) (c : Scale V f.s f.m)
    (l w : V) : Prop :=
  let N := reduceBase EV ⟨f.N,f.Nz_mem.1⟩
  let z := reduceBase EV ⟨f.z,f.Nz_mem.2⟩
  let v := f.inverseN EV
  residue V l * (N^2*residue V l + (residue V c.s)^2) = 0 ∧
    FaceRows c.e c.s c.m l N z ∧
    FaceRows c.e c.s (c.s*v-c.m) (w*v-(c.s*v)^2-l) N (N/z)

def Fiber.PoleRows : Prop :=
  ∀ (V : ValuationSubring F) (EV : ∀ x ∈ layer d k j 1, x ∈ V) (c : Scale V f.s f.m),
    f.Polar c ∧
    ∀ l w : V, (l : F) = (c.e : F)^2 * f.ell →
      (w : F) = (c.e : F)^2 * d f.s → residue V w = 0 → f.Residuals EV c l w

theorem Fiber.algebraic_of_pole_rows (rows : f.PoleRows) : f.AlgebraicPair := by
  by_contra bad
  obtain ⟨V,EV,⟨c⟩⟩ := exists_scale (E:=layer d k j 1) (x:=f.s) (y:=f.m) bad
  letI : CharZero (ResidueField V) := residue_charZero EV
  obtain ⟨polar,atTop⟩ := rows V EV c
  obtain ⟨l,w,lell,ws,wr⟩ := f.polar_lift polar
  obtain ⟨top,left,right⟩ := atTop l w lell ws wr
  have inv : residue V (f.inverseN EV) = (reduceBase EV ⟨f.N,f.Nz_mem.1⟩)⁻¹ :=
    map_inv₀ (reduceBase EV) ⟨f.N,f.Nz_mem.1⟩
  exact c.ne (both_faces c.small wr c.chart (reduce_ne EV f.Nz_mem.1 f.N_ne)
    (reduce_ne EV f.Nz_mem.2 f.z_ne) inv top left right)

open QSR.Target QSR.LocalJet
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem measured_of_pole_rows (h : Ready u m) {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (alts : Alternatives h f) (rows : f.PoleRows) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) := by
  have alg := f.algebraic_of_pole_rows rows
  rcases alts with (a|b)|ok
  · exact (a alg.1).elim
  · exact (b alg.2).elim
  · exact ok

end QSR.Integration.Ord.AxisField
