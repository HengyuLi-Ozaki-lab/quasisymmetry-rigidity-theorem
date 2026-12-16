import FlowI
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
open ScaleI

theorem track (ne : η≠0) (mz : z∈O) (mr : r∈O)
    (p : Span O η η (η*δ z-gz z r x)) (q : Span O η η (η*δ r-gr z r x))
    (dx : η*δ x=y)
    (hq : eqQ2g (x-2) z (4*z^2*r+4*z) y (η*δ y)/η∈O) :
    let a := x-px z r
    let b := y-py z r
    Span O η η (η*δ a-adot z r a b) ∧ Span O η η (4*(η*δ b)-bdot z r a b) ∧
    Span O η η (η*δ (r^3)-cdot z r a) := by
  simp only [adot,bdot,cdot,add_sub_cancel]
  obtain ⟨dx₀,dy₀,dr₀⟩ := dev z r η
  have mxz : -(-6*r+24*r^2)∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have mxr : -(-6*z+48*z*r)∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have myz : -4*(-12*r-48*(z-1)*r^2)∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have myr : -4*(-12*z-48*z*(z-2)*r)∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have mc : 3*r^2∈O := O.toSubring.mul_mem (ofNat_mem O.toSubring 3) (O.toSubring.pow_mem mr 2)
  refine ⟨?_,?_,?_⟩
  · rw [map_sub,mul_sub,dx,dx₀]
    convert (p.mul mxz).plus (q.mul mxr) using 1
    unfold dpx
    ring
  · rw [map_sub,mul_sub η,dy₀]
    convert ((Span.left hq ne).plus (p.mul myz)).plus (q.mul myr) using 1
    unfold dpy rowQ eqQ2g
    ring
  · rw [dr₀]
    convert q.mul mc using 1
    ring

end QSR.Integration.Ord.AxisField.Lower.CubicI
