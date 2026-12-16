import Assembly6

/-! Raw variables for the permanent branch. d denotes the arclength derivative
of the positive curvature k, before scaling or reflecting the labels. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm

variable (c : Coeff) (k d : ℝ)
def en := d^2 + c.a*c.b*k^2 + c.a^2/k^2
def acc := c.a^2/k^3-c.a*c.b*k
def data : Low :=
  ((k,d/(c.a*k)),(d,2*c.a/k^4-en c k d/(c.a*k^2)),
    (acc c k,-8*c.a*d/k^5+2*en c k d*d/(c.a*k^3)))
end QSR.Integration.Ord.Lead.Perm
