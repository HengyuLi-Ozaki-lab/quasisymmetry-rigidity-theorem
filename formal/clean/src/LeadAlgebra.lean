import Assembly3

/-! Elimination of the fourth derivative in R. All functions here are finite
expressions, with the entries of the two 2-jets stored in Low. The derivative
formulas and their application to a real moving mark are separate below. -/

noncomputable section
namespace QSR.Integration.Ord.Lead

structure Coeff where
  a : ℝ
  b : ℝ
  l : ℝ
  K : ℝ
  p : Fin 3 → ℝ

def zero (y : Low) : Low := (y.1,y.2.1,0)

variable (c : Coeff) (y : Low)
def k := y.1.1
def j := y.1.2
def d := y.2.1.1
def e := y.2.1.2
def i := y.2.2.1
def f := y.2.2.2
def g := c.a/k y^2-k y^2*(c.b+c.a*j y^2+e y)
def tau := (g c y + c.l)/2 - c.a/k y^2

def U₀ := -d y/k y^2-tau c y*k y*j y
def V₀ := d y*j y+k y*e y+tau c y/k y
def W₀ := -tau c y*k y
def V₁ := V₀ c y + c.b*k y
def W₁ := W₀ c y - c.a/k y
def Z₁ := d y - c.a*(k y*j y)

def t₀ := -((c.b+e y)*j y*k y^2 + d y*j y^2*k y - d y/k y^3)/2
def t₁ := ((c.a*j y^2-c.b-e y)*k y^2+c.a/k y^2-2*d y*j y*k y)/2
def t₂ := (c.a*j y*k y^2-d y*k y)/2

def dt₀ :=
  -c.b*d y*j y*k y-c.b*e y*k y^2/2-d y^2*j y^2/2-3*d y^2/(2*k y^4)-
  2*d y*e y*j y*k y-e y^2*k y^2/2-f y*j y*k y^2/2-i y*j y^2*k y/2+i y/(2*k y^3)
def dt₁ :=
  c.a*d y*j y^2*k y-c.a*d y/k y^3+c.a*e y*j y*k y^2-c.b*d y*k y-
  d y^2*j y-2*d y*e y*k y-f y*k y^2/2-i y*j y*k y
def dt₂ := c.a*d y*j y*k y+c.a*e y*k y^2/2-d y^2/2-i y*k y/2

def u₀ := (c.p 0 + (-1+U₀ c y^2 + V₁ c y*V₀ c y) + (2*dt₀ c y + c.b*t₁ c y))/(2*k y)
def u₁ := (c.p 1 + (U₀ c y*W₀ c y + V₁ c y*d y + W₁ c y*U₀ c y + Z₁ c y*V₀ c y) +
  (2*dt₁ c y + (c.b*2*t₂ c y - c.a*2*t₀ c y)))/(2*k y)
def u₂ := (c.p 2 + (W₁ c y*W₀ c y+Z₁ c y*d y) + (2*dt₂ c y-c.a*t₁ c y))/(2*k y)
def v₀ := -k y^2*(2*u₀ c y-j y*u₁ c y)
def v₁ := -k y^2*(u₁ c y-j y*2*u₂ c y)/2

def wc := k y*v₀ c y-2/k y*u₂ c y-2*k y*j y*v₁ c y
def wb := 2*(d y/k y-c.a*j y)^2+(g c y)^2/2+
  c.l/2*(k y^2*(c.b+c.a*j y^2)+c.a/k y^2)-c.l^2/2-
  k y^2*(c.p 0-j y*c.p 1+j y^2*c.p 2-1)-c.p 2/k y^2

set_option maxHeartbeats 9000000 in
theorem cancel (hk : k y ≠ 0) : wc c y = wb c y := by
  unfold wc wb v₀ v₁ u₀ u₁ u₂ V₁ W₁ Z₁ V₀ U₀ W₀ tau g t₀ t₁ t₂ dt₀ dt₁ dt₂
  field_simp
  ring

def dg := -2*c.a*d y/k y^3 -2*k y*d y*(c.b+c.a*j y^2+e y)-k y^2*(2*c.a*j y*e y+f y)
def dw := 4*(d y/k y-c.a*j y)*(i y/k y-d y^2/k y^2-c.a*e y)+g c y*dg c y+
  c.l/2*(2*k y*d y*(c.b+c.a*j y^2)+k y^2*(2*c.a*j y*e y)-2*c.a*d y/k y^3)-
  (2*k y*d y*(c.p 0-j y*c.p 1+j y^2*c.p 2-1)+k y^2*(-e y*c.p 1+2*j y*e y*c.p 2))+
  2*c.p 2*d y/k y^3

def pre := -u₁ c y/k y-k y*j y*v₀ c y

def M := k y*(2*d y-c.a*k y*j y) +
  (k y*(tau c y*u₁ c y+2*c.b*v₁ c y) - (W₁ c y*u₁ c y+Z₁ c y*v₀ c y) +
    2*(t₂ c y+U₀ c y*u₂ c y+V₁ c y*v₁ c y-
    (k y*t₂ c y-tau c y*v₁ c y-c.a*u₁ c y)/k y-
     k y*j y*(tau c y*u₂ c y-c.a*v₀ c y))) +
   (dw c y - d y*v₀ c y - 2*d y/k y^2*u₂ c y +
     2*(d y*j y+k y*e y)*v₁ c y)
def rho := M c y + c.a*pre c y

def P := 8*(d y/k y-c.a*j y)/(c.a*k y)
def Q := -4*k y^2*(g c y/2)/c.a

def slope := rho c (zero y)
def reduced := slope c y / c.a
def total := rho c y / c.a

set_option maxHeartbeats 12000000 in
theorem principal (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    total c y = reduced c y + P c y * i y + Q c y * f y := by
  unfold total reduced slope rho M pre v₀ v₁ u₀ u₁ u₂ V₁ W₁ Z₁ V₀ U₀ W₀ tau dw dg Q P g t₀ t₁ t₂ dt₀ dt₁ dt₂
  simp only [show k (zero y) = k y from rfl,show d (zero y) = d y from rfl,
    show j (zero y) = j y from rfl,show e (zero y) = e y from rfl,
    show i (zero y) = 0 from rfl,show f (zero y) = 0 from rfl]
  field_simp
  ring

def x₀ := 2*(k y*(tau c y*u₀ c y+c.b*v₀ c y)-W₁ c y*u₀ c y) +
  (t₁ c y+U₀ c y*u₁ c y+V₁ c y*v₀ c y)-
  (k y*t₁ c y-tau c y*v₀ c y+2*c.b*u₂ c y-2*c.a*u₀ c y)/k y-
  k y*j y*(tau c y*u₁ c y+2*c.b*v₁ c y)-
  d y/k y^2*u₁ c y+(d y*j y+k y*e y)*v₀ c y

def xr := 2*k y*(2*V₀ c y+c.b*k y) - (-2*tau c y*k y-c.a/k y)/k y-
  k y*j y*(2*d y-c.a*k y*j y)-c.K

def remainder := xr c y + x₀ c y + (2*c.a*j y-2*d y/k y)*M c y/c.a
end QSR.Integration.Ord.Lead
