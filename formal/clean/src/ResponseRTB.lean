import DataTB
import ReadRTB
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




variable {scale ρ ss Z I a b l p r w x d e g t f j o s2 s1 s3 : K}
  {V D Y Q i₀ a₀ b₀ l₀ p₀ r₀ : ResidueField O}

theorem responseR (bnd : Scale O scale ρ)
    (h : Data O scale ρ ss Z I a b l p r w x d e g t f j o s2 s1 s3 V D Y Q i₀ a₀ b₀ l₀ p₀ r₀)
    (sm : Reduces O (evalR a b l p r s2 s1 s3 w x d e t f j/ρ) 0) :
    -V*(-V*a₀*b₀*l₀ + 4*V*a₀*p₀+4*V*a₀-2*V*b₀*r₀+8*a₀)*Q -8*i₀*a₀*(2*D+3*V)*(V+1)*(D-V-2)*Y=0 := by
  have lit := Layer.num O scale ρ
  have eq := ((((((((((((((((((((lit 16).mul bnd h.ra).mul bnd (h.rd.square bnd)).sub ((((lit 8).mul bnd h.ra).mul bnd h.rd).mul bnd (h.rw.square bnd))).add (((((lit 72).mul bnd h.ra).mul bnd h.rd).mul bnd h.rw).mul bnd h.rx)).sub ((((lit 32).mul bnd h.ra).mul bnd h.rd).mul bnd (h.rx.square bnd))).sub ((((lit 16).mul bnd h.ra).mul bnd h.re).mul bnd h.rw)).add ((((lit 16).mul bnd h.ra).mul bnd h.re).mul bnd h.rx)).add (((lit 16).mul bnd h.ra).mul bnd (h.rf.square bnd))).add (((((lit 40).mul bnd h.ra).mul bnd h.rf).mul bnd h.rt).mul bnd h.rw)).sub (((((lit 32).mul bnd h.ra).mul bnd h.rf).mul bnd h.rt).mul bnd h.rx)).add ((((lit 16).mul bnd h.ra).mul bnd h.rj).mul bnd h.rt)).sub ((((lit 8).mul bnd h.ra).mul bnd (h.rt.square bnd)).mul bnd (h.rw.square bnd))).add (((((lit 8).mul bnd h.ra).mul bnd (h.rt.square bnd)).mul bnd h.rw).mul bnd h.rx)).add ((((lit 64).mul bnd h.ra).mul bnd (h.rw.cube bnd)).mul bnd h.rx)).sub ((((lit 56).mul bnd h.ra).mul bnd (h.rw.square bnd)).mul bnd (h.rx.square bnd))).add ((((lit 8).mul bnd h.ra).mul bnd h.rw).mul bnd (h.rx.cube bnd))).add (h.rs1.mul bnd ((((((((((lit 20).neg).mul bnd h.ra).mul bnd h.rf).mul bnd h.rl).mul bnd h.rw).add (((((lit 16).mul bnd h.ra).mul bnd h.rf).mul bnd h.rl).mul bnd h.rx)).sub ((((lit 8).mul bnd h.ra).mul bnd h.rj).mul bnd h.rl)).add (((((lit 8).mul bnd h.ra).mul bnd h.rl).mul bnd h.rt).mul bnd (h.rw.square bnd))).sub ((((((lit 8).mul bnd h.ra).mul bnd h.rl).mul bnd h.rt).mul bnd h.rw).mul bnd h.rx)))).add (h.rs2.mul bnd ((((((((h.ra.mul bnd h.rb).mul bnd h.rl).mul bnd (h.rw.square bnd)).add (((lit 4).mul bnd h.ra).mul bnd h.rd)).sub ((((lit 4).mul bnd h.ra).mul bnd h.rp).mul bnd (h.rw.square bnd))).sub (((lit 4).mul bnd h.ra).mul bnd (h.rw.square bnd))).add ((((lit 12).mul bnd h.ra).mul bnd h.rw).mul bnd h.rx)).add ((((lit 2).mul bnd h.rb).mul bnd h.rr).mul bnd (h.rw.square bnd))))).add (h.rs3.mul bnd (((((((((((lit 40).mul bnd (h.ra.square bnd)).mul bnd h.rd).mul bnd h.rt).add ((((lit 16).mul bnd (h.ra.square bnd)).mul bnd h.rf).mul bnd h.rw)).sub ((((lit 72).mul bnd (h.ra.square bnd)).mul bnd h.rf).mul bnd h.rx)).add (((lit 16).mul bnd (h.ra.square bnd)).mul bnd h.rj)).sub (((lit 24).mul bnd (h.ra.square bnd)).mul bnd (h.rt.cube bnd))).add ((((lit 16).mul bnd (h.ra.square bnd)).mul bnd h.rt).mul bnd (h.rw.square bnd))).add (((((lit 128).mul bnd (h.ra.square bnd)).mul bnd h.rt).mul bnd h.rw).mul bnd h.rx)).sub ((((lit 24).mul bnd (h.ra.square bnd)).mul bnd h.rt).mul bnd (h.rx.square bnd)))))
  simp only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero,
    one_mul,mul_one,zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0)] at eq
  have a := eq.drop (by linear_combination (64*Z^3*a*x - 8*Z^2*a*d - 56*Z^2*a*x^2 + 72*Z*a*d*x - 16*Z*a*e + 8*Z*a*x^3 + 16*a*d^2 - 32*a*d*x^2 + 16*a*e*x)*h.i2)
    (by linear_combination (32*I*Z^3*a^2*ss^3 - 8*I*Z^2*a^2*ss^3*x + 40*I*Z*a^2*d*ss^3 - 40*I*Z*a^2*ss^3*x^2 - 40*I*a^2*d*ss^3*x + 16*I*a^2*ss^3*x^3)*h.i2) sm
  linear_combination a-(0)*h.j2

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
