import ShiftTB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

structure Hyp (h : Ready u m) (O : ValuationSubring K) (η : K) (R : ResidueField O)
    (i : ℂ) (γ ρ : K) (D Y Q : ResidueField O) : Prop where
  g : ClockW0j h O η R
  hi : i^2= -1
  rw : Reduces O (η*W h) (-R)
  bnd : Scale O (η*k h) ρ
  mul : γ=η/ρ
  mg : γ∈intrinsic h
  dg : Reduces O (η*δ γ/γ) (-D)
  v : Reduces O (γ*shift h i) Y
  q : Reduces O ((η*k h)^2/ρ) Q

theorem Hyp.tz (p : Hyp h O η R i γ ρ D Y Q) :
    Reduces O (η*tilt h i) (-R) := by
  rw [tilt,mul_add]
  have a : turn i*realInclusion m.a*((k h)⁻¹)^2∈O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem (p.g.co i) (p.g.co (m.a:ℂ)))
      (O.pow_mem (as_member p.g.st) 2)
  simpa only [add_zero] using p.rw.add (smulW1f p.g.te a)

theorem Hyp.smallTilt (p : Hyp h O η R i γ ρ D Y Q) :
    Reduces O (γ*η*(δ (tilt h i)+(tilt h i)^2)) 0 := by
  rw [law h p.hi]
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have u : Reduces O (γ*η) 0 := by
    have v := smulW1f p.g.st (O.toSubring.mul_mem (as_member p.g.st) p.bnd.mt)
    convert v using 1
    rw [p.mul]
    field_simp [p.bnd.nz,nk]
    <;> ring
  have a : q68 h∈O := O.toSubring.mul_mem (p.g.co (m.a:ℂ)) (p.g.co (m.b:ℂ))
  have b : 2*realInclusion m.a*(γ*shift h i)*(k h)⁻¹^2∈O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem (ofNat_mem O.toSubring 2) (p.g.co (m.a:ℂ))) (as_member p.v))
      (O.pow_mem (as_member p.g.st) 2)
  convert (smulW1f u a).neg.sub (smulW1f p.g.te b) using 1 <;> ring

theorem Hyp.jets (p : Hyp h O η R i γ ρ D Y Q) :
    Reduces O (γ*η*sh1 h i) (D*Y) ∧
    Reduces O (γ*η^2*sh2 h i) (D*Y*(D+R)) ∧
    Reduces O (γ*η^3*sh3 h i) (D*Y*(D+R)*(D+2*R)) := by
  have g := p.g
  have ng : γ≠0 := by rw [p.mul];exact div_ne_zero g.ne p.bnd.nz
  obtain ⟨_,ms,ma,mb⟩ := shiftMem h i
  have ri : Reduces O (turn i) (putConstant g.co i) := g.co.specialize i
  have ja : Reduces O (γ*η*sh1 h i) (D*Y) := by
    have f := jetW1i h g.still p.mg ng ms p.dg p.v
    convert f.add (ri.mul p.smallTilt) using 1
    · linear_combination γ*η*(offset1 h i)
    ring
  have de := CommonTA.logStep g ng p.dg
  have ne := mul_ne_zero ng g.ne
  have jb : Reduces O (γ*η*η*sh2 h i) (D*Y*(D+R)) := by
    have f := jetW1i h g.still (mul_mem p.mg g.me) ne ma de ja
    have two : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using EqualAD.numV O 2
    convert f.add (((two.neg.mul ri).mul p.tz).mul p.smallTilt) using 1
    · linear_combination γ*η^2*(offset2 h i)
    ring
  refine ⟨ja,by convert jb using 1;ring,?_⟩
  have f := jetW1i h g.still (mul_mem (mul_mem p.mg g.me) g.me) (mul_ne_zero ne g.ne)
    mb (CommonTA.logStep g ne de) jb
  have six : Reduces O 6 6 := by simpa only [Nat.cast_ofNat] using EqualAD.numV O 6
  convert f.add (((six.mul ri).mul (p.tz.pow 2)).mul p.smallTilt) using 1
  · linear_combination γ*η^3*(offset3 h i)
  ring

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
