import TrackI
import ObsI
import AdotI
import BdotI
import CdotI
import MatrixI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}

theorem read (co : ConstantsIn O) (g : Tangent69 h O η)
    (rz : Reduces O z n) (nn : n≠0) (dz : Pair74 h O η 1 n (n*(2-n)))
    (rr : Reduces O r 0) (ra : Reduces O a 0) (rb : Reduces O b 0)
    (ma : a∈intrinsic h) (mb : b∈intrinsic h) (mr : r∈intrinsic h)
    (ha : ScaleI.Span O η η (η*δ a-adot z r a b))
    (hb : ScaleI.Span O η η (4*(η*δ b)-bdot z r a b))
    (hc : ScaleI.Span O η η (η*δ (r^3)-cdot z r a))
    (eq : obs z r a b/η∈O) (se : Reduces O (N*η) 0)
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    A=0 ∧ U=0 ∧ C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have qa := transfer se ha (adot_read rz rr ra rb sa sb sc)
  have qb := transfer se hb (bdot_read rz rr ra rb sa sb sc)
  have qc := transfer se hc (cdot_read rz rr ra rb sa sb sc)
  have L := (obs_read rz rr ra rb sa sb sc).unique (principal se (ScaleI.Span.left eq g.ne))
  refine determinant g co nn dz ⟨a,ma,sa,by rw [mul_assoc];exact qa⟩
    ⟨b,mb,sb,?_⟩ ⟨r^3,pow_mem mr _,sc,by rw [mul_assoc];exact qc⟩ L
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have q := qb.div four (by norm_num)
  rw [mul_left_comm, mul_div_cancel_left₀ _ (show (4:K)≠0 by norm_num)] at q
  rw [mul_assoc]
  convert q using 1
  ring

theorem extract {ρ : K} {L₀ : ResidueField O} (nρ : ρ≠0)
    (sm : Reduces O (ρ⁻¹*η) L₀) (ne : L₀≠0) (sa : Reduces O (ρ⁻¹*a) A) :
    a/η∈O := by
  simpa only [mul_div_mul_left _ _ (inv_ne_zero nρ)] using as_member (sa.div sm ne)

end QSR.Integration.Ord.AxisField.Lower.CubicI
