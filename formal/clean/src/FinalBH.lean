import BoundBH
import CollapseBH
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}


theorem Incoming.findShadow (s : Incoming h O η σ) : ∃ τ, Aligned O σ τ := by
  letI : CharZero (ResidueField O) := s.st.co.characteristic
  let A := σ 9*σ 14
  let r := σ 10
  let q := along r A
  let τ := shadow σ q
  let B := solB q
  let R := solR q B
  have ma : A/r^2∈O := as_member s.ra
  obtain ⟨rq,sq,nq,sa,hx⟩ := pull_param s.st.co s.nr s.st.x ma
  change Reduces O (q/r) (1/2) at rq
  change Reduces O q 0 at sq
  change q≠0 at nq
  change r=(1+A)*(q*(2+A))-4*A-2*A^2 at hx
  obtain ⟨hp,hb⟩ := reduceB s.st.co sq
  have hr : Reduces O R 2 := reduceR s.st.co sq hb
  obtain ⟨_,rt,nt⟩ := s.st.t
  have nT := rt.nonzero nt
  have hy : τ 10=(1+al q)*(q*(2+al q))-4*al q-2*al q^2 := by
    rw [←line_q hp];exact shadowX nT q
  have x : τ 10=q*R := (shadowX nT q).trans (expandR hp)
  have rr : Reduces O (τ 10/r) 1 := by
    rw [x,←div_mul_eq_mul_div]
    convert rq.mul hr using 1
    norm_num
  have sr : Reduces O (τ 10) 0 := by rw [x];exact red_mul sq (as_member hr)
  have nr : τ 10≠0 := by rw [x]; exact mul_ne_zero nq (hr.nonzero (by norm_num))
  obtain ⟨_,hh,nh⟩ := s.invHalf
  obtain ⟨hA,mem⟩ := shadowMem s.st.co (as_member (hh.inv nh)) s.st.mem nq sq rt nt
  refine ⟨τ,⟨put σ q,rfl,s.st.frame.sq,?_⟩,shadowBase σ q,shadowBlank σ q,
    nr,rr,?_,hA,mem⟩
  · rw [quadEval,putA nT,show put σ q 10=ll q from rfl,quad_q hp]
    ring
  · intro θ d
    have f := parameterFactor hx hy
    have m1 : al q/(τ 10)^2∈O := by
      have t := as_member hA
      rw [slope,shadowA nT] at t
      exact t
    have mas : A∈O := as_member sa
    have mal : al q∈O := by
      rw [(b2 hp).1]
      exact O.toSubring.mul_mem (O.pow_mem (as_member sq) 2) (as_member hb)
    have m2 : (q-2)*(A+al q)+3*q-4∈O :=
      O.toSubring.sub_mem (O.toSubring.add_mem
        (O.toSubring.mul_mem (O.toSubring.sub_mem (as_member sq) (ofNat_mem _ 2))
          (O.toSubring.add_mem mas mal))
        (O.toSubring.mul_mem (ofNat_mem _ 3) (as_member sq))) (ofNat_mem _ 4)
    rw [slope,slope,shadowA nT] at d
    exact radius_rel s.st.co s.nr nr s.st.x sr m2 ma m1 f d

theorem impossible (tan : Tangent69 h O η) (s : Incoming h O η σ) : False := by
  obtain ⟨τ,a⟩ := s.findShadow
  exact a.collapse s tan

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
