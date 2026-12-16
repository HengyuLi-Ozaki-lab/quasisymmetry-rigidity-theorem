import Assembly29

noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2400000
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def k := inc (curvature h)
def j := inc (shear h)
def fr := frame (domainParams h r)
def q := jet2 (fr h r) (completeLayers (domainParams h r))
def g := (completeLayers (domainParams h r)).three (q h r)
def p := solve (fr h r) (g h r)

def GM := -3*k h^2*(p h r).t 0 ()+2*k h^2*j h*(p h r).t 1 ()-
  (1/k h^2+k h^2*j h^2)*(p h r).t 2 ()
def GY := -k h^2*(p h r).t 1 ()+2*k h^2*j h*(p h r).t 2 ()-
  3*(1/k h^2+k h^2*j h^2)*(p h r).t 3 ()

variable (f : Fiber δ (k h) (j h))

structure Quad : Prop where
  t : ∀ i, (q h r).t i () ∈ L h 1
  u : ∀ i, f.W 1 ((q h r).u i ())
  v : ∀ i, f.W 1 ((q h r).v i ())
  pure : f.W 1 ((q h r).h ())
  trace : k h*(q h r).v 0 () - 2/k h*(q h r).u 2 () -
    2*k h*j h*(q h r).v 1 () ∈ L h 1

structure Coeff : Prop where
  hk : k h ≠ 0
  km : k h ∈ L h 1
  jm : j h ∈ L h 1
  dk : δ (k h) ∈ L h 1
  dj : δ (j h) ∈ L h 1
  tau : (fr h r).τ () ∈ L h 1
  a : (fr h r).a ∈ L h 1
  b : (fr h r).b ∈ L h 1
  bx : ((fr h r).BX ()).1 ∈ L h 1 ∧ ((fr h r).BX ()).2.1 ∈ L h 1 ∧
    ((fr h r).BX ()).2.2 ∈ L h 1
  bym : ((fr h r).BY ()).1 ∈ L h 1 ∧ ((fr h r).BY ()).2.1 ∈ L h 1 ∧
    ((fr h r).BY ()).2.2 ∈ L h 1

structure LowerBound : Prop where
  rad : ∀ i, f.W 2 ((g h r).rad i ())
  lng : ∀ i, f.W 2 ((g h r).lng i ())
  vol : ∀ i, f.W 2 ((g h r).vol i ())
  rot : ∀ i, f.W 3 ((g h r).rot i ())

theorem rate1 (ds : f.W 1 (δ f.s)) {x : K} (hx : f.W 1 x) : f.W 2 (δ x) := by
  obtain ⟨a,b,c,ma,mb,mc,e⟩ := hx.affine
  rw [e,Derivation.map_add,Derivation.map_add,Derivation.leibniz,Derivation.leibniz]
  simp only [smul_eq_mul]
  exact ((f.first_weight _ ma).up (by decide) |>.add
    (((Fiber.W.left mb ds).up (by decide)).add (Fiber.W.rad.mul (f.first_weight _ mb)))).add
      ((Fiber.W.left mc Fiber.W.jerk).add (Fiber.W.turn.mul (f.first_weight _ mc)))

end QSR.Integration.Ord.AxisField.Third
