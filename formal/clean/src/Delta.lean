import Symbol
noncomputable section
namespace QSR.Integration.Ord.Lead
namespace Var
variable (c : Coeff) (y : Low) (z : Pair)
def u0 := (-j y^2+1/k y^4)*z.1/2-j y*k y*z.2/2
def u1 := -j y*z.1-k y*z.2/2
def u2 (z : Pair) := -z.1/2
def v0 := -k y^2*(2*u0 y z-j y*u1 y z)
def v1 := -k y^2*(u1 y z-2*j y*u2 z)/2
def pr := P c y*z.1+Q c y*z.2
def vh := (pr c y z+u1 y z/k y+k y*j y*v0 y z)/(2*k y)
def T0 := -(u0 y z/k y+k y*j y*vh c y z)/3
def T1 := -(u1 y z/k y+k y*j y*v0 y z+k y*vh c y z)/3
def T2 := -(u2 z/k y+k y*j y*v1 y z+k y*v0 y z)/3
def T3 := -k y*v1 y z/3
def lng (u v s t : ℝ) := 2*U₀ c y*u+(V₀ c y+V₁ c y)*v+(W₀ c y+W₁ c y)*s+(d y+Z₁ c y)*t
def L1 := lng c y (u1 y z) (v0 y z) (u0 y z) (vh c y z)
def L2 := lng c y (u2 z) (v1 y z) (u1 y z) (v0 y z)
def L3 := lng c y 0 0 (u2 z) (v1 y z)
def dg3 := cov (k y) (j y)
    ((L1 c y z + (c.b*2*T2 y z-c.a*3*T0 c y z))/2)
    ((L2 c y z + (c.b*3*T3 y z-c.a*2*T1 c y z))/2)
    ((L3 c y z - c.a*T2 y z)/2) -
    dwCoeff (k y) (j y) (d y) (e y) (T1 c y z) (T2 y z) (T3 y z)
def U0 := T0 c y z/k y
def U1 := T1 c y z/k y
def U2 := T2 y z/k y
def U3 := T3 y z/k y
def B0 := -k y^2*(3*U0 c y z-j y*U1 c y z)
def B1 := -k y^2*(U1 c y z-j y*U2 y z)
def B2 := -k y^2*(U2 y z-3*j y*U3 y z)/3
def dy3 :=
  (k y * (tau c y * U2 y z + 3*c.b*B2 y z - 2*c.a*B0 c y z) -
    (W₁ c y*U2 y z+Z₁ c y*B1 c y z)) +
  3 * ((U₀ c y*U3 y z + V₁ c y*B2 y z) -
    (-tau c y*B2 y z-c.a*U2 y z) / k y -
    k y*j y*(tau c y*U3 y z-c.a*B1 c y z)) -
  dwPos (k y) (j y) (d y) (e y) (B1 c y z) (U3 y z) (B2 y z)
def target := (-c.a*j y*k y^2/6*P c y-c.a*Q c y/k y^3)*z.1+
  (-c.a*j y*k y^2/6*Q c y+c.a*k y^3*P c y/4)*z.2
end Var
end QSR.Integration.Ord.Lead
