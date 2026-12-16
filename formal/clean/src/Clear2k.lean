import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

theorem clear2k {O : ValuationSubring K} {f η r E d b u m a q : K} {M Q : ResidueField O}
    (ne : η≠0) (nr : r≠0) (h : η=r*E) (he : Reduces O E 0)
    (sm : f/η^2∈O) (ad : a∈O) (iu : u∈O) (rm : Reduces O m M) (nm : M≠0)
    (rq : Reduces O q Q) (eq : 8*f=r*d)
    (bq : a*d=m*(b+r*q)+E*(r*u)) :
    Reduces O (r⁻¹*b) (-Q) := by
  have rt := smulW1f he (O.toSubring.sub_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (show (8:K)∈O from natCast_mem _ 8) ad) (as_member he)) sm) iu)
  have go : E*(8*a*E*(f/η^2)-u)=m*(r⁻¹*b+q) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nr)
    have h1 : r^2*E^2*(f/η^2)=f := by rw [←mul_pow,←h,mul_div_cancel₀ _ (pow_ne_zero _ ne)]
    have h2 : r*r⁻¹=1 := mul_inv_cancel₀ nr
    linear_combination 8*a*h1+a*eq+r*bq-r*m*b*h2
  rw [go] at rt
  have out := (rt.div rm nm).sub rq
  rw [mul_div_cancel_left₀ _ (rm.nonzero nm),add_sub_cancel_right,zero_div,zero_sub] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
