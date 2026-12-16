import Forms36

/-! Cancellation of the longitude and spin against the derivatives of
the two trace forms. The curvature rate, shear rate and torsion in the
algebraic identity need not satisfy any extra equation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5100000
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem cancel_algebra (k j a b d e τ X Z : K) (hk : k ≠ 0) :
    let c := j*k^2
    let A := a/(8*k^5)
    let u0 := A*((1-c^2)*X-2*c*Z)
    let u1 := A*(-2*k^2*(c*X+Z))
    let u2 := A*(-k^4*X)
    let v0 := A*((c^2-1)*Z-2*c*X+0)
    let v1 := A*(2*k^2*(c*Z-X))
    let v2 := A*(k^4*Z)
    let ax := 2*(-d/k^2-τ*(k*j))
    let bx := 2*(d*j+k*e+τ/k+b*k)-b*k
    let ay := 2*(-τ*k-a/k)+a/k
    let byv := 2*(d-a*(k*j))+a*(k*j)
    let t := fun i => -(a/(24*k^6))*re3 k c X Z i
    let l0 := u0*ax+v0*bx
    let l1 := (u1*ax+v1*bx)+(u0*ay+v0*byv)
    let l2 := (u2*ax+v2*bx)+(u1*ay+v1*byv)
    let l3 := u2*ay+v2*byv
    let z0 := sh0 a b (t 0) (t 1) (t 2) (t 3) l0
    let z1 := sh1 a b (t 0) (t 1) (t 2) (t 3) l1
    let z2 := sh2 a b (t 0) (t 1) (t 2) (t 3) l2
    let z3 := sh3 a b (t 0) (t 1) (t 2) (t 3) l3
    CM k j z0 z1 z2 = dotM k j d e (t 0) (t 1) (t 2) ∧
    CY k j z1 z2 z3 = dotY k j d e (t 1) (t 2) (t 3) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have t0 : re3 k (j*k^2) X Z 0 = (1-3*(j*k^2)^2)*X+((j*k^2)^3-3*(j*k^2))*Z := rfl
  have t1 : re3 k (j*k^2) X Z 1 = 3*k^2*(-2*(j*k^2)*X+((j*k^2)^2-1)*Z) := rfl
  have t2 : re3 k (j*k^2) X Z 2 = 3*k^4*(-X+(j*k^2)*Z) := rfl
  have t3 : re3 k (j*k^2) X Z 3 = k^6*Z := rfl
  dsimp only
  constructor <;> simp only [CM,CY,dotM,dotY,sh0,sh1,sh2,sh3,t0,t1,t2,t3] <;>
    field_simp (config := { maxDischargeDepth := 60 }) [hk] <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem cancel_terms :
    let κ := k h
    let J := j h
    let a := (fr h r).a
    let b := (fr h r).b
    let ax := 2*((fr h r).BX ()).2.1
    let bx := 2*((fr h r).BX ()).2.2-b*κ
    let ay := 2*((fr h r).BY ()).2.1+a/κ
    let byv := 2*((fr h r).BY ()).2.2+a*(κ*J)
    let t := fun i => CT h r i 0
    let l0 := QU0 h r 1*ax+QH h r f 1*bx
    let l1 := (QU1 h r 1*ax+QV0 h r 1*bx)+(QU0 h r 1*ay+QH h r f 1*byv)
    let l2 := (QU2 h r 1*ax+QV1 h r 1*bx)+(QU1 h r 1*ay+QV0 h r 1*byv)
    let l3 := QU2 h r 1*ay+QV1 h r 1*byv
    let z0 := sh0 a b (t 0) (t 1) (t 2) (t 3) l0
    let z1 := sh1 a b (t 0) (t 1) (t 2) (t 3) l1
    let z2 := sh2 a b (t 0) (t 1) (t 2) (t 3) l2
    let z3 := sh3 a b (t 0) (t 1) (t 2) (t 3) l3
    CM κ J z0 z1 z2 = dotM κ J (δ κ) (δ J) (t 0) (t 1) (t 2) ∧
    CY κ J z1 z2 z3 = dotY κ J (δ κ) (δ J) (t 1) (t 2) (t 3) := by
  have hk := (coeff h r).hk
  obtain ⟨x,y⟩ := magnetic_columns (domainParams h r) () hk δ.map_zero
  have inv : δ (1/k h) = -δ (k h)/(k h)^2 := by
    rw [deriv_div δ _ _ hk,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
  have prod : δ (k h*j h) = δ (k h)*j h + k h*δ (j h) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  have xe : (fr h r).BX () =
      (1,-δ (k h)/(k h)^2-(fr h r).τ ()*(k h*j h),
       δ (k h)*j h+k h*δ (j h)+(fr h r).τ ()/k h+(fr h r).b*k h) := by
    rw [←inv,←prod]
    exact x
  have ye : (fr h r).BY () =
      (0,-(fr h r).τ ()*k h-(fr h r).a/k h,δ (k h)-(fr h r).a*(k h*j h)) := y
  rw [xe,ye]
  exact cancel_algebra (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h))
    ((fr h r).τ ()) (Xlead h r 2) (Ylead h r 2) hk

end QSR.Integration.Ord.AxisField.Third
