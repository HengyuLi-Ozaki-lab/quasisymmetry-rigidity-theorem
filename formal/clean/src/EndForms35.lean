import Shapes35

/-! Linear forms left by the cubic normal and binormal slots. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000
attribute [local instance] axisModule subModuleSelf subModuleBase

def yForm (k j a b d e t xn xv yn yv : K) (u : Fin 4 → K) (v : Fin 3 → K) :=
  k*(t*u 2+3*b*v 2-2*a*v 0) - (yn*u 2+yv*v 1) +
  3*((xn*u 3+xv*v 2) - (0-t*v 2-a*u 2)/k - k*j*(t*u 3-a*v 1)) -
  d*v 1 - 3*u 3*d/k^2 + 3*(d*j+k*e)*v 2

def eForm (k j a b d e t xn xv yn yv : K) (u : Fin 4 → K) (v : Fin 3 → K) :=
  k*(t*u 1+2*b*v 1)-(yn*u 1+yv*v 0)+(xn*u 2+xv*v 1) -
    (0-t*v 1+3*b*u 3-2*a*u 1)/k -
    k*j*(t*u 2+3*b*v 2-2*a*v 0) - d*v 0 - u 2*d/k^2 + (d*j+k*e)*v 1 -
    a*(u 1/k+k*j*v 0)

def forced (A : K → K → K → K → K → K → K → K → K → K → K → (Fin 4 → K) → (Fin 3 → K) → K)
    (k j a b d e t X Z : K) :=
  A k j a b d e t (-d/k^2-t*(k*j)) (d*j+k*e+t/k+b*k)
    (-t*k-a/k) (d-a*(k*j))
    (fun i => -(a/(24*k^7))*re3 k (j*k^2) X Z i)
    (fun i => a/(24*k^7)*im3 k (j*k^2) X Z i)

end QSR.Integration.Ord.AxisField.Third
