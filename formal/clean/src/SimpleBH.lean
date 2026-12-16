import PointBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}

noncomputable def pq (q : K) := q^2-2
noncomputable def eqr (q : K) := q^2-4*q+2
noncomputable def al (q : K) := -2*q^2/pq q
noncomputable def ll (q : K) := -4*q/pq q
noncomputable def xx (q : K) := 4*q*eqr q/(pq q)^2
noncomputable def zz (B L : K) := B*(2+2*B-L)
noncomputable def vv (B L : K) :=
  -12*B^4+8*B^3*L-48*B^3+24*B^2*L-54*B^2+16*B*L-12*B
noncomputable def tilt (q : K) := -(pq q)^3/(8*(eqr q)^2)

variable {q W T : K}
theorem quad_q (hp : pq q≠0) : ll q^2=4*al q+2*al q^2 := by
  unfold al ll
  field_simp
  unfold pq
  ring

theorem line_q (hp : pq q≠0) : ll q=q*(2+al q) := by
  unfold al ll
  field_simp
  unfold pq
  ring

theorem xx_q (hp : pq q≠0) :
    (1+al q)*ll q-4*al q-2*al q^2=xx q := by
  unfold xx al ll
  field_simp
  unfold pq eqr
  ring

theorem tilt_q (nq : q≠0) (hp : pq q≠0) (he : eqr q≠0) :
    al q/xx q^2=tilt q := by
  unfold al xx tilt
  field_simp
  ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
