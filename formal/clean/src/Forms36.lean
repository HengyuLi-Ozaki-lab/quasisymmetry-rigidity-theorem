import Assembly35

/-! Coefficients of the two trace forms, holding the slot variables
fixed when differentiating. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000

def CM (k j a b c : K) := -3*k^2*a + 2*k^2*j*b - (1/k^2+k^2*j^2)*c
def CY (k j a b c : K) := -k^2*a + 2*k^2*j*b - 3*(1/k^2+k^2*j^2)*c
def dotM (k j d e a b c : K) := -6*k*d*a + (4*k*d*j+2*k^2*e)*b -
    (-2*d/k^3+2*k*d*j^2+2*k^2*j*e)*c
def dotY (k j d e a b c : K) := -2*k*d*a + (4*k*d*j+2*k^2*e)*b -
    3*(-2*d/k^3+2*k*d*j^2+2*k^2*j*e)*c

def sh0 (_a b _t0 t1 _t2 _t3 l0 : K) := (l0+b*t1)/2
def sh1 (a b t0 _t1 t2 _t3 l1 : K) := (l1+(2*b*t2-3*a*t0))/2
def sh2 (a b _t0 t1 _t2 t3 l2 : K) := (l2+(3*b*t3-2*a*t1))/2
def sh3 (a _b _t0 _t1 t2 _t3 l3 : K) := (l3-a*t2)/2

end QSR.Integration.Ord.AxisField.Third
