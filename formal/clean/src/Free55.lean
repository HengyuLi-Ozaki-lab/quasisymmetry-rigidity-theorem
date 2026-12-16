import Assembly54
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)


inductive Term55 where
  | atom (n : ℕ)
  | lit (n : ℕ)
  | add (x y : Term55)
  | mul (x y : Term55)
  | neg (x : Term55)
  | inv (x : Term55)
  | der (x : Term55)
  | sub (x y : Term55)
  | div (x y : Term55)
  | pow (x : Term55) (n : ℕ)

/-- Order as in A53/CompleteProjection.py with the derivative slots
17 to 28, C₂ at 29 and cubic density slots 30 to 33. -/
noncomputable def symbol55 (n : ℕ) : K :=
  if n = 0 then k h else
  if n = 1 then j h else
  if n = 2 then realInclusion m.a else
  if n = 3 then realInclusion m.b else
  if n = 4 then realInclusion m.lam else
  if n = 5 then realInclusion r.K₀ else
  if n = 6 then realInclusion (r.p₂ 0) else
  if n = 7 then realInclusion (r.p₂ 1) else
  if n = 8 then realInclusion (r.p₂ 2) else
  if n = 9 then realInclusion (r.m₂ 0) else
  if n = 10 then realInclusion (r.m₂ 1) else
  if n = 11 then realInclusion (r.m₂ 2) else
  if n = 12 then realInclusion (r.f₃ 0) else
  if n = 13 then realInclusion (r.f₃ 1) else
  if n = 14 then realInclusion (r.f₃ 2) else
  if n = 15 then realInclusion (r.f₃ 3) else
  if n = 16 then realInclusion r.n₂ else
  if n = 17 then δ^[1] (k h) else
  if n = 18 then δ^[2] (k h) else
  if n = 19 then δ^[3] (k h) else
  if n = 20 then δ^[4] (k h) else
  if n = 21 then δ^[5] (k h) else
  if n = 22 then δ^[6] (k h) else
  if n = 23 then δ^[1] (j h) else
  if n = 24 then δ^[2] (j h) else
  if n = 25 then δ^[3] (j h) else
  if n = 26 then δ^[4] (j h) else
  if n = 27 then δ^[5] (j h) else
  if n = 28 then δ^[6] (j h) else
  if n = 29 then realInclusion r.C₂ else
  if n = 30 then realInclusion (r.m₃ 0) else
  if n = 31 then realInclusion (r.m₃ 1) else
  if n = 32 then realInclusion (r.m₃ 2) else
  if n = 33 then realInclusion (r.m₃ 3) else
  if n = 34 then δ^[7] (k h) else
  if n = 35 then δ^[7] (j h) else
  0

noncomputable def read55 : Term55 → K :=
  @Term55.rec (fun _ => K) (symbol55 h r) (fun n => (n:K))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ a => δ a)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

end QSR.Integration.Ord.AxisField.Lower
