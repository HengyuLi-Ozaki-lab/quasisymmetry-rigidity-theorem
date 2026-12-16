import Motion0ar
import Drive0ar
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 240000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {N κ β η T J : ℝ} {x σ : K}

theorem move (c : HarmonicGt.Orbit h N κ β η T J x σ) :
    Moving (drive m.b) (realInclusion N) (realInclusion κ)
      (realInclusion (m.b*m.lam)) (realInclusion T) (realInclusion J)
      (realInclusion (m.a*m.b^3)) x (realInclusion m.b*σ) := by
  refine ⟨stay _ _,stay _ _,stay _ _,stay _ _,stay _ _,stay _ _,?_,?_,?_⟩
  · rw [rate,c.dx];ring
  · rw [rate1,c.ds,map_mul,map_pow]
    change _^2*(realInclusion N*(realInclusion m.a*realInclusion m.b)*_)=_
    unfold wave
    ring
  rw [mul_pow,c.sq,map_mul,map_pow]
  change _^2*(realInclusion m.a*realInclusion m.b*_)=_
  ring

theorem leading (c : HarmonicGt.Orbit h N κ β η T J x σ) :
    let n := realInclusion N
    let a := realInclusion m.a
    let b := realInclusion m.b
    let v := quad (realInclusion T) (realInclusion J) x
    let s := b*σ
    let A := realInclusion κ
    let M := realInclusion (m.a*m.b^3)
    4*b^2*U₀ h=A*v ∧ s^2=M*cap (realInclusion T) (realInclusion J) x ∧
    b*W h*v=x*s ∧ b*X h*v=n*(x+realInclusion T)*s ∧
    b*torque h*v=tau0 n (realInclusion (m.b*m.lam)) A (realInclusion T) (realInclusion J) x := by
  intro n a b v s A M
  have mo := move c
  have na : a≠0 := (map_ne_zero realInclusion).mpr m.a_ne
  have nb : b≠0 := (map_ne_zero realInclusion).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have nA : A≠0 := (map_ne_zero realInclusion).mpr c.nk
  have ru : 4*b^2*U₀ h=A*v := by
    have p : 4*b^2/A*U₀ h=v := c.vu
    rw [div_mul_eq_mul_div,div_eq_iff nA] at p
    exact p.trans (mul_comm _ _)
  have ry : 4*b^3*mass h=A*x*s := by
    have p : 4*b^2/A*mass h=x*σ := c.vy
    rw [div_mul_eq_mul_div,div_eq_iff nA] at p
    unfold s
    linear_combination b*p
  have rw0 : b*W h*v=x*s := by
    apply mul_left_cancel₀ nA
    change 4*b^3*(U₀ h*W h)=_ at ry
    linear_combination ry - b*W h*ru
  have rx : b*X h*v=n*(x+realInclusion T)*s := by
    have d := congrArg (fun z => drive m.b z) ru
    dsimp only [b,v,A] at d
    simp only [pow_two,Derivation.leibniz,smul_eq_mul,stay,mo.v,
      show drive m.b 4=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast (drive m.b) 4,
      rate m.b (U₀ h),du] at d
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero nA)
    unfold slope at d
    unfold b n s A
    linear_combination d - 2*realInclusion m.b*X h*ru
  have dg : 4*b^4*δ (mass h)=A*n*M*(cap (realInclusion T) (realInclusion J) x+
      x*wave (realInclusion T) x) := by
    have d := congrArg (fun z => drive m.b z) ry
    rw [show b^3=realInclusion (m.b^3) from (map_pow realInclusion _ _).symm] at d
    change drive m.b (4*realInclusion (m.b^3)*mass h) =
      drive m.b (realInclusion κ*x*(realInclusion m.b*σ)) at d
    rw [Derivation.leibniz,Derivation.leibniz (drive m.b) 4,stay,
      show drive m.b 4=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast (drive m.b) 4,
      Derivation.leibniz (drive m.b) (realInclusion κ*x),Derivation.leibniz (drive m.b) (realInclusion κ),
      stay,mo.ds,mo.dx,rate, map_pow] at d
    simp only [smul_eq_mul] at d
    unfold b A n M
    linear_combination d+realInclusion κ*realInclusion N*mo.sq
  refine ⟨ru,mo.sq,rw0,rx,?_⟩
  have ss : s^2=a*b^3*cap (realInclusion T) (realInclusion J) x := by
    convert mo.sq using 1
    rw [map_mul,map_pow]
  rw [show M=a*b^3 by unfold M a b;rw [map_mul,map_pow]] at dg
  rw [map_mul]
  exact tau a b (realInclusion m.lam) n A _ _ _ s _ _ _ _ _ na nb ss ry rx c.vp dg (shearHere h)
end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
