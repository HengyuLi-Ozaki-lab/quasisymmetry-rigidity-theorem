import Assembly35

/-! Linear terms from the four quadratic derivative contractions and the
four remaining parts of the tangential recursion. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000

structure DataG where
  k : K
  j : K
  a : K
  b : K
  d : K
  e : K
  t : K
  U : K
  V : K
  W : K
  Z : K
  G : K

structure Slots where
  u : K
  w : K
  r : K
  h : K
  v : K
  l : K

namespace DataG
variable (c : DataG) (p : Slots)

def n0 := (-c.t*p.h+c.b*p.w)/c.k + c.k*c.j*(c.t*p.u+c.b*p.v)+2*(c.U*p.u+c.V*p.h)
def n1 := (-c.t*p.v+2*c.b*p.r-2*c.a*p.u)/c.k+
   c.k*c.j*(c.t*p.w+2*c.b*p.l-2*c.a*p.h)+c.k*(c.t*p.u+c.b*p.v)+
   2*(c.U*p.w+c.V*p.v)+2*(c.W*p.u+c.Z*p.h)
def n2 := (-c.t*p.l-c.a*p.w)/c.k+c.k*c.j*(c.t*p.r-c.a*p.v)+
   c.k*(c.t*p.w+2*c.b*p.l-2*c.a*p.h)+2*(c.U*p.r+c.V*p.l)+2*(c.W*p.w+c.Z*p.v)
def n3 := c.k*(c.t*p.r-c.a*p.v)+2*(c.W*p.r+c.Z*p.l)

def e0 := -(2*(c.k*(c.t*p.u+c.b*p.v)-(c.W*p.u+c.Z*p.h))+
  (c.U*p.w+c.V*p.v)-(-c.t*p.v+2*c.b*p.r-2*c.a*p.u)/c.k-
  c.k*c.j*(c.t*p.w+2*c.b*p.l-2*c.a*p.h))
def e1 (s : K) := c.G*s-c.d*p.v-2*c.d/c.k^2*p.r+2*(c.d*c.j+c.k*c.e)*p.l
def e2 := -(2*c.k*c.d*(2*p.u-c.j*p.w))+c.k^2*c.e*p.w
def e3 := -(c.k*c.d*(p.w-c.j*2*p.r))+c.k^2*c.e*p.r

def L := 1/c.k^2+c.k^2*c.j^2
def mTrace (s : K) :=
  (-3*c.k^2*(-c.n0 p/3)+2*c.k^2*c.j*(-c.n1 p/3)-c.L*(-c.n2 p/3))+
  c.j*c.k^2/6*c.e0 p - c.L/6*c.e1 p s + c.e2 p/(2*c.k)
def yTrace (s : K) :=
  (-c.k^2*(-c.n1 p/3)+2*c.k^2*c.j*(-c.n2 p/3)-3*c.L*(-c.n3 p/3))+
  c.k^2/6*c.e0 p - c.j*c.k^2/6*c.e1 p s + c.e3 p/c.k
end DataG

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def coefficientsG : DataG :=
  ⟨k h,j h,(fr h r).a,(fr h r).b,δ (k h),δ (j h),(fr h r).τ (),
   ((fr h r).BX ()).2.1,((fr h r).BX ()).2.2,((fr h r).BY ()).2.1,((fr h r).BY ()).2.2,
   areaScale h r⟩

def leadingQ : Slots :=
  ⟨QU0 h r 0,QU1 h r 0,QU2 h r 0,QH h r f 0,QV0 h r 0,QV1 h r 0⟩

def realQ : Slots :=
  ⟨(q h r).u 0 (),(q h r).u 1 (),(q h r).u 2 (),(q h r).h (),(q h r).v 0 (),(q h r).v 1 ()⟩

end QSR.Integration.Ord.AxisField.Third
