import FifthParams

/-! A sparse polynomial in the constant parameters at each u-power.
Differentiate only in (u,v), with v^2 = M u - u^2 - c^2. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four Four.Sparse QSR.Target QSR.LocalJet

def horner (E : Env) : List Poly → ℝ → ℝ
  | [],_ => 0
  | p :: ps,u => ev E p + u * horner E ps u

def slopeH (E : Env) : List Poly → ℝ → ℝ
  | [],_ => 0
  | _ :: ps,u => horner E ps u + u * slopeH E ps u

theorem horner_rate (E : Env) (ps : List Poly) (u : ℝ) :
    HasDerivAt (horner E ps) (slopeH E ps u) u := by
  induction ps with
  | nil => exact hasDerivAt_const u 0
  | cons p ps h =>
    have d := ((hasDerivAt_id' u).mul h).const_add (ev E p)
    simpa only [one_mul] using d

structure Part where
  P : List Poly
  Q : List Poly
  du : ℕ
  dc : ℕ
  dM : ℕ
  den : ℕ

def Part.weight (b : Part) (c M : ℝ) : ℝ := (b.den:ℝ) * c^b.dc * M^b.dM

def Part.pos (b : Part) (E : Env) (c M u v : ℝ) : ℝ :=
  (horner E b.P u + v * horner E b.Q u) / u^b.du / b.weight c M

def Part.rate (b : Part) (E : Env) (c M u v : ℝ) : ℝ :=
  let L := M*u-u^2-c^2
  (u*(2*v*slopeH E b.P u + (M-2*u)*horner E b.Q u + 2*L*slopeH E b.Q u) -
    2*(b.du:ℝ)*(v*horner E b.P u+L*horner E b.Q u)) / u^(b.du+1) / b.weight c M

theorem Part.derivative {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (b : Part) (pin : Pivot.PinneyCase m) (E : Env) (s : ℝ) :
    HasDerivAt (fun r => b.pos E (Pivot.c m) (Pivot.M m) (Pivot.X m r) (Pivot.Y m r))
      (b.rate E (Pivot.c m) (Pivot.M m) (Pivot.X m s) (Pivot.Y m s)) s :=
  conic_frac pin s (b.weight (Pivot.c m) (Pivot.M m)) b.du
    (horner_rate E b.P _) (horner_rate E b.Q _)

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
