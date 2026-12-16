import Rates37

/-! Principal contractions of the quadratic slots. Before using the
radial identity the two errors are explicit multiples of a single scalar.
No jet coordinate other than curvature and a is inverted. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 9000000

noncomputable def frameG (k j a b d e t : K) : DataG :=
  ⟨k,j,a,b,d,e,t,-d/k^2-t*(k*j),d*j+k*e+t/k+b*k,-t*k-a/k,d-a*(k*j),a^2/(8*k^4)⟩

noncomputable def slotsG (k j a X Z s : K) : Slots :=
  let A := a/(8*k^5)
  let c := j*k^2
  ⟨A*((1-c^2)*X-2*c*Z),A*(-2*k^2*(c*X+Z)),A*(-k^4*X),
   A*((c^2-1)*Z-2*c*X+s),A*(2*k^2*(c*Z-X)),A*(k^4*Z)⟩

theorem algebra_G (k j a b d e t X Z s : K) (hk : k ≠ 0) (ha : a ≠ 0) :
    let c := frameG k j a b d e t
    let w := slotsG k j a X Z s
    let x := (4*k/a)*d+(-4*k^2*j)
    let y := (2*k^4/a)*e+(2*k^4*(b/a+j^2)-2)
    let l := 2*t+a/k^2+k^2*(b+a*j^2+e)
    c.yTrace w s - a^2/(8*k^4)*(x*Z-y*X+x*s/4) =
      a^2*j/(48*k^2)*(s-2*(x*X+y*Z)) ∧
    c.mTrace w s - j*c.yTrace w s - a^2/(16*k^6)*(3*y/2-1+k^2*l/a)*s =
      a^2/(12*k^6)*(s-2*(x*X+y*Z)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro c w x y l
  have first : c.yTrace w s = a^2*j/(48*k^2)*(s-2*(x*X+y*Z)) +
      a^2/(8*k^4)*(x*Z-y*X+x*s/4) := by
    simp only [DataG.yTrace,DataG.n1,DataG.n2,DataG.n3,DataG.e0,DataG.e1,DataG.e3,
      DataG.L,c,w,frameG,slotsG,x,y]
    field_simp (config := { maxDischargeDepth := 95 }) [hk,ha]
    ring
  refine ⟨sub_eq_iff_eq_add.mpr first,?_⟩
  rw [first]
  simp only [DataG.mTrace,DataG.n0,DataG.n1,DataG.n2,DataG.e0,DataG.e1,DataG.e2,
    DataG.L,c,w,frameG,slotsG,x,y,l]
  field_simp (config := { maxDischargeDepth := 95 }) [hk,ha]
  ring

end QSR.Integration.Ord.AxisField.Third
