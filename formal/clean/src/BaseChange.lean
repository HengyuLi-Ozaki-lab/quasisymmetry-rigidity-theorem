import BaseVertical

/-! Exact increments for the contracted, lower-order part of the third tangential row.
The dependence on the two highest coordinates is affine. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Var

variable (c : Coeff) (y : Low) (z : Pair) (t : ℝ)

def db1 := (-tau c y*v0 y z+2*c.b*u2 z-2*c.a*u0 y z)/k y +
   k y*j y*(tau c y*u1 y z+2*c.b*v1 y z-2*c.a*vh c y z)+
   k y*(tau c y*u0 y z+c.b*v0 y z)+
   2*(U₀ c y*u1 y z+V₁ c y*v0 y z)+2*(W₁ c y*u0 y z+Z₁ c y*vh c y z)
def db2 := (-tau c y*v1 y z-c.a*u1 y z)/k y +
   k y*j y*(tau c y*u2 z-c.a*v0 y z)+
   k y*(tau c y*u1 y z+2*c.b*v1 y z-2*c.a*vh c y z)+
   2*(U₀ c y*u2 z+V₁ c y*v1 y z)+2*(W₁ c y*u1 y z+Z₁ c y*v0 y z)
def db3 := k y*(tau c y*u2 z-c.a*v0 y z)+2*(W₁ c y*u2 z+Z₁ c y*v1 y z)
def dx0 := 2*(k y*(tau c y*u0 y z+c.b*v0 y z)-W₁ c y*u0 y z)+
  (U₀ c y*u1 y z+V₁ c y*v0 y z)-
  (-tau c y*v0 y z+2*c.b*u2 z-2*c.a*u0 y z)/k y-
  k y*j y*(tau c y*u1 y z+2*c.b*v1 y z)-
  d y/k y^2*u1 y z+(d y*j y+k y*e y)*v0 y z
def dC := -dx0 c y z-2*(2*c.a*k y*j y-d y)*vh c y z-
   d y/k y^2*u1 y z+(d y*j y+k y*e y)*v0 y z
def dE := 4*(d y/k y-c.a*j y)*z.1/k y - g c y*k y^2*z.2 -
     d y*v0 y z - 2*d y/k y^2*u2 z + 2*(d y*j y+k y*e y)*v1 y z
def dL := -(k y*d y*(u1 y z-j y*2*u2 z)) + k y^2*e y*u2 z
def baseDelta := cov (k y) (j y) (-db1 c y z/3) (-db2 c y z/3) (-db3 c y z/3) +
  k y^2/6*(dC c y z-j y*dE c y z) + dL y z/k y

set_option maxHeartbeats 1200000

theorem up_b1 (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    b1 c (up y z t) = b1 c y + t * db1 c y z := by
  simp only [b1,db1,up_k,up_j,up_d,up_tau,up_U₀,up_V₀,up_W₀,up_V₁,up_W₁,up_Z₁,up_t₁,
    up_u0 c y z t hk,up_u1 c y z t hk,up_u2 c y z t hk,up_v0 c y z t hk,up_v1 c y z t hk,
    up_vh c y z t ha hk]
  ring

theorem up_b2 (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    b2 c (up y z t) = b2 c y + t * db2 c y z := by
  simp only [b2,db2,up_k,up_j,up_d,up_tau,up_U₀,up_V₁,up_W₁,up_Z₁,up_t₂,
    up_u1 c y z t hk,up_u2 c y z t hk,up_v0 c y z t hk,up_v1 c y z t hk,up_vh c y z t ha hk]
  ring

theorem up_b3 (hk : k y ≠ 0) :
    b3 c (up y z t) = b3 c y + t * db3 c y z := by
  simp only [b3,db3,up_k,up_tau,up_W₁,up_Z₁,up_u2 c y z t hk,up_v0 c y z t hk,up_v1 c y z t hk]
  ring

theorem up_x0 (hk : k y ≠ 0) :
    x₀ c (up y z t) = x₀ c y + t * dx0 c y z := by
  simp only [x₀,dx0,up_k,up_j,up_d,up_e,up_tau,up_U₀,up_V₁,up_W₁,up_t₁,
    up_u0 c y z t hk,up_u1 c y z t hk,up_u2 c y z t hk,up_v0 c y z t hk,up_v1 c y z t hk]
  ring

theorem up_C (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    C c (up y z t) = C c y + t * dC c y z := by
  simp only [C,dC,up_k,up_j,up_d,up_e,up_x0 c y z t hk,up_vh c y z t ha hk,
    show xr c (up y z t) = xr c y from rfl,up_u1 c y z t hk,up_v0 c y z t hk]
  ring

theorem up_E (hk : k y ≠ 0) :
    E c (up y z t) = E c y + t * dE c y z := by
  simp only [E,dE,dw,dg,up_k,up_j,up_d,up_e,up_i,up_f,up_g,
    up_u2 c y z t hk,up_v0 c y z t hk,up_v1 c y z t hk]
  ring

theorem up_L (hk : k y ≠ 0) :
    L c (up y z t) = L c y + t * dL y z := by
  simp only [L,dL,up_k,up_j,up_d,up_e,up_u1 c y z t hk,up_u2 c y z t hk]
  ring

theorem up_baseG (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    baseG c (up y z t) = baseG c y + t * baseDelta c y z := by
  simp only [baseG,baseDelta,cov,up_k,up_j,up_b1 c y z t ha hk,up_b2 c y z t ha hk,
    up_b3 c y z t hk,up_C c y z t ha hk,up_E c y z t hk,up_L c y z t hk]
  ring

end QSR.Integration.Ord.Lead.Var
