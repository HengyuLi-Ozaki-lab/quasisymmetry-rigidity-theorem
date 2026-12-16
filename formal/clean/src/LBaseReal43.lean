import Base41

/-! Scalar radial primitive in the real two-jet coordinates. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Radial
open Lead
variable (c : Lead.Coeff) (y : Low)

def x0 := 4*Lead.k y/c.a*Lead.d y-4*Lead.k y^2*Lead.j y
def y0 := 2*Lead.k y^4/c.a*Lead.e y+(2*Lead.k y^4*(c.b/c.a+Lead.j y^2)-2)
def n0 := x0 c y^2+y0 c y^2
def dx := 4/c.a*(Lead.d y^2+Lead.k y*Lead.i y) -
  4*(2*Lead.k y*Lead.d y*Lead.j y+Lead.k y^2*Lead.e y)
def dy := 2/c.a*(4*Lead.k y^3*Lead.d y*Lead.e y+Lead.k y^4*Lead.f y)+
  2*(4*Lead.k y^3*Lead.d y*(c.b/c.a+Lead.j y^2)+Lead.k y^4*(2*Lead.j y*Lead.e y))
def dn := 2*(x0 c y*dx c y+y0 c y*dy c y)
def rest := -2*c.p 0*Lead.j y*Lead.k y^2+c.p 1*Lead.j y^2*Lead.k y^2+
  c.p 1/Lead.k y^2-c.p 1*c.b*Lead.k y^2/c.a+2*c.p 2*Lead.j y*c.b*Lead.k y^2/c.a+
  3*Lead.j y*Lead.k y^2

set_option maxHeartbeats 14000000 in
theorem identity (ha : c.a ≠ 0) (hk : Lead.k y ≠ 0) :
    Lead.total c y - (c.a/(4*Lead.k y^4)*dn c y +
      x0 c y*(1/2-n0 c y*c.a^2/(4*Lead.k y^6))-n0 c y*Lead.j y*c.a^2/Lead.k y^4)
      = rest c y := by
  unfold Lead.total rho M pre v₀ v₁ u₀ u₁ u₂ V₁ W₁ Z₁ V₀ U₀ W₀ tau dw dg
    Lead.g t₀ t₁ t₂ dt₀ dt₁ dt₂ rest dn n0 dx dy x0 y0
  field_simp (config := { maxDischargeDepth := 60 }) [ha,hk]
  ring

end QSR.Integration.Ord.AxisField.Third.Radial
