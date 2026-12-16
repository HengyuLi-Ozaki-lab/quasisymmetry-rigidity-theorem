import Regular129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 58000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}


noncomputable def coefficient129 (A w x z I a b lam p5 p6 p7 p8 : K) : K :=
  (((((15*(a*w))+((-((121*I)*(A*(a*a))))+(-((82*a)*(w*z)))))+((-((66*p7)*((A*A)*(a*a))))+((-((12*I)*(a*p5)))+((36*I)*(a*lam)))))+((((48*a)*(w*(x*x)))+(((56*a)*(w*x))+(-((374*I)*(A*(x*(a*a)))))))+(((-((192*p7)*(x*((A*A)*(a*a)))))+(-((56*I)*(A*((a*a)*(x*x))))))+((-((24*I)*(a*(p5*x))))+(-((12*I)*(a*(lam*z))))))))+((((-((11*A)*(a*(w*(lam*lam)))))+(((11*I)*((A*A)*((a*a)*(lam*lam))))+((72*I)*(a*(lam*x)))))+((((88*I)*(A*(p6*(a*a))))+((102*I)*(A*(z*(a*a)))))+((-((66*(I*A))*(a*(p7*w))))+(-((44*(I*A))*(a*(b*p8)))))))+(((-((32*(A*a))*(w*(x*(lam*lam)))))+((-((22*(I*A))*(b*(lam*(a*a)))))+((32*(I*x))*((A*A)*((a*a)*(lam*lam))))))+((((256*(I*A))*(p6*(x*(a*a))))+(-((192*(I*A))*((a*p7)*(w*x)))))+((-((128*(I*A))*((a*b)*(p8*x))))+(-((64*(I*A))*((b*lam)*(x*(a*a))))))))))

theorem regular129 (co : ConstantsIn O) {ρ G A w x z I a b lam p5 p6 p7 p8 : K}
    (rA : Regular129 h O ρ G A)
    (rw : Regular129 h O ρ G w)
    (rx : Regular129 h O ρ G x)
    (rz : Regular129 h O ρ G z)
    (rI : Regular129 h O ρ G I)
    (ra : Regular129 h O ρ G a)
    (rb : Regular129 h O ρ G b)
    (rlam : Regular129 h O ρ G lam)
    (rp5 : Regular129 h O ρ G p5)
    (rp6 : Regular129 h O ρ G p6)
    (rp7 : Regular129 h O ρ G p7)
    (rp8 : Regular129 h O ρ G p8)
    (mem : ρ/G ∈ O) : Regular129 h O ρ G (coefficient129 A w x z I a b lam p5 p6 p7 p8) := by
  have n (j : ℕ) := (slow_nat114 h co j).regular129 mem
  exact ((((((n 15).mul (ra.mul rw)).add (((((n 121).mul rI).mul (rA.mul (ra.mul ra))).neg).add ((((n 82).mul ra).mul (rw.mul rz)).neg))).add (((((n 66).mul rp7).mul ((rA.mul rA).mul (ra.mul ra))).neg).add (((((n 12).mul rI).mul (ra.mul rp5)).neg).add (((n 36).mul rI).mul (ra.mul rlam))))).add (((((n 48).mul ra).mul (rw.mul (rx.mul rx))).add ((((n 56).mul ra).mul (rw.mul rx)).add ((((n 374).mul rI).mul (rA.mul (rx.mul (ra.mul ra)))).neg))).add ((((((n 192).mul rp7).mul (rx.mul ((rA.mul rA).mul (ra.mul ra)))).neg).add ((((n 56).mul rI).mul (rA.mul ((ra.mul ra).mul (rx.mul rx)))).neg)).add (((((n 24).mul rI).mul (ra.mul (rp5.mul rx))).neg).add ((((n 12).mul rI).mul (ra.mul (rlam.mul rz))).neg))))).add (((((((n 11).mul rA).mul (ra.mul (rw.mul (rlam.mul rlam)))).neg).add ((((n 11).mul rI).mul ((rA.mul rA).mul ((ra.mul ra).mul (rlam.mul rlam)))).add (((n 72).mul rI).mul (ra.mul (rlam.mul rx))))).add (((((n 88).mul rI).mul (rA.mul (rp6.mul (ra.mul ra)))).add (((n 102).mul rI).mul (rA.mul (rz.mul (ra.mul ra))))).add (((((n 66).mul (rI.mul rA)).mul (ra.mul (rp7.mul rw))).neg).add ((((n 44).mul (rI.mul rA)).mul (ra.mul (rb.mul rp8))).neg)))).add ((((((n 32).mul (rA.mul ra)).mul (rw.mul (rx.mul (rlam.mul rlam)))).neg).add (((((n 22).mul (rI.mul rA)).mul (rb.mul (rlam.mul (ra.mul ra)))).neg).add (((n 32).mul (rI.mul rx)).mul ((rA.mul rA).mul ((ra.mul ra).mul (rlam.mul rlam)))))).add (((((n 256).mul (rI.mul rA)).mul (rp6.mul (rx.mul (ra.mul ra)))).add ((((n 192).mul (rI.mul rA)).mul ((ra.mul rp7).mul (rw.mul rx))).neg)).add (((((n 128).mul (rI.mul rA)).mul ((ra.mul rb).mul (rp8.mul rx))).neg).add ((((n 64).mul (rI.mul rA)).mul ((rb.mul rlam).mul (rx.mul (ra.mul ra)))).neg))))))


variable (r : Remaining)
noncomputable def correct129 (i : ℂ) (x z : K) : K :=
  coefficient129 ((k h)⁻¹^2) (W h) x z (algebraMap ℂ K i) (realInclusion m.a)
    (realInclusion m.b) (realInclusion m.lam) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))

theorem correct_rate129 (co : ConstantsIn O) {ρ G x z : K}
    (i : ℂ) (mem : ρ/G ∈ O) (ra : Slow114 h O (((k h)^2)⁻¹)) (rw : Slow114 h O (read55 h r W74))
    (rx : Regular129 h O ρ G x) (rz : Regular129 h O ρ G z) :
    Regular129 h O ρ G (correct129 h r i x z) := by
  rw [(readS74 h r).2.2.1] at rw
  rw [← inv_pow] at ra
  have c (a : ℂ) := (slow_constant114 h co a).regular129 mem
  exact regular129 h co (ra.regular129 mem) (rw.regular129 mem) rx rz (c i)
    (c m.a) (c m.b) (c m.lam) (c r.K₀) (c (r.p₂ 0)) (c (r.p₂ 1)) (c (r.p₂ 2)) mem

end QSR.Integration.Ord.AxisField.Lower

