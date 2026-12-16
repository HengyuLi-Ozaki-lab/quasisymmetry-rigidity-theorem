import PinArclength
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm

def rawR (c : Coeff) (k d : ℝ) :=
  -c.K - 2*en c k d*c.p 0/c.a + 2*en c k d/c.a + en c k d*c.l*c.b/(2*c.a) +
  c.p 2*(en c k d-3*k^2*c.a*c.b)*c.b/c.a^2+3*c.l+3*k^2*c.b*c.p 0-6*k^2*c.b-
  c.l^2*c.b/2-3*c.p 1*k*d*c.b/c.a

end QSR.Integration.Ord.Lead.Perm
