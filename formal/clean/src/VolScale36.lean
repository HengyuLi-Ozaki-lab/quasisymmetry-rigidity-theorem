import Volume36

/-! Real leading symbols for the volume slots. The radial velocity is
retained in both components affected by the pure binormal term. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2200000

private theorem jac_scale (a k c X Z s : K) (hk : k ≠ 0) :
    let A := a/(8*k^5)
    let b := a^2/(16*k^6)
    let V := X^2+Z^2
    let u0 := A*((1-c^2)*X-2*c*Z)
    let u1 := A*(-2*k^2*(c*X+Z))
    let u2 := A*(-k^4*X)
    let p := A*((c^2-1)*Z-2*c*X+s)
    let v0 := A*(2*k^2*(c*Z-X))
    let v1 := A*(k^4*Z)
    2*(u0*v0-p*u1) = b*(s*(c*X+Z)-(1+c^2)*V)/k^2 ∧
    4*(u0*v1-p*u2) = b*(s*X-2*c*V) ∧
    2*(u1*v1-v0*u2) = (-(b*k^2)*V) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp [hk] <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem volume_scale (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r 1
    let Z := Ylead h r 1
    let V := X^2+Z^2
    let c := tilt h
    let w := fun i => (g h r).vol i ()
    let b := dotScale h r
    f.W 1 (w 0 - b*(f.s*(c*X+Z)-(1+c^2)*V)/(k h)^2) ∧
    f.W 1 (w 1 - b*(f.s*X-2*c*V)) ∧
    f.W 1 (w 2 - (-(b*(k h)^2)*V)) := by
  intro X Z V c w b
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have four : (4:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 4
  obtain ⟨x,y,z⟩ := volume_three h r f rows mf
  obtain ⟨u0,u1,u2,p,v0,v1⟩ := quad_seq h r f rows mf
  obtain ⟨e0,e1,e2⟩ := jac_scale (fr h r).a (k h) c X Z f.s (coeff h r).hk
  have j0 := Fiber.Sym.left two (((u0 0).mul (v0 0)).sub ((p 0).mul (u1 0)))
  have j1 := Fiber.Sym.left four (((u0 0).mul (v1 0)).sub ((p 0).mul (u2 0)))
  have j2 := Fiber.Sym.left two (((u1 0).mul (v1 0)).sub ((v0 0).mul (u2 0)))
  exact ⟨((j0.congr e0).test (w 0)).mp x, ((j1.congr e1).test (w 1)).mp y,
    ((j2.congr e2).test (w 2)).mp z⟩

end QSR.Integration.Ord.AxisField.Third
