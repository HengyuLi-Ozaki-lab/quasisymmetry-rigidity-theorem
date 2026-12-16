import DefsAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


theorem fRead {n t w L J H A C D : K} {n₀ t₀ w₀ L₀ J₀ H₀ A₀ C₀ D₀ : ResidueField O}
    (rn : Reduces O n n₀)
    (rt : Reduces O t t₀)
    (rw : Reduces O w w₀)
    (rL : Reduces O L L₀)
    (rJ : Reduces O J J₀)
    (rH : Reduces O H H₀)
    (rA : Reduces O A A₀)
    (rC : Reduces O C C₀)
    (rD : Reduces O D D₀) (nt : t₀≠0) :
    Reduces O (f n t w L J H A C D) (f n₀ t₀ w₀ L₀ J₀ H₀ A₀ C₀ D₀) := by
  simpa only [Nat.cast_ofNat] using
    (((((((((((((((((((((((((((((((((((((num O 6144).neg).mul rA).mul (rn.pow 3)).sub (((num O 25344).mul rA).mul (rn.pow 2))).add (((num O 4608).mul rA).mul rn)).add (((num O 1024).mul rC).mul (rn.pow 3))).add (((num O 2304).mul rC).mul (rn.pow 2))).sub ((((num O 6912).mul rD).mul (rn.pow 2)).div rt nt)).add (((num O 9216).mul (rH.pow 2)).mul (rn.pow 2))).sub (((num O 18432).mul (rH.pow 2)).mul rn)).add ((((num O 512).mul rH).mul (rn.pow 3)).mul rt)).add ((((num O 2304).mul rH).mul (rn.pow 2)).mul rt)).add ((((num O 32256).mul rH).mul (rn.pow 2)).mul rw)).sub ((((num O 18944).mul rH).mul rn).mul rt)).sub ((((num O 64512).mul rH).mul rn).mul rw)).add ((((num O 512).mul rJ).mul (rn.pow 3)).mul rt)).add ((((num O 2304).mul rJ).mul (rn.pow 2)).mul rt)).sub ((((num O 8704).mul rJ).mul (rn.pow 2)).mul rw)).sub ((((num O 512).mul rJ).mul rn).mul rt)).add ((((num O 2048).mul rL).mul (rn.pow 4)).mul rt)).add ((((num O 31744).mul rL).mul (rn.pow 3)).mul rt)).add ((((num O 69632).mul rL).mul (rn.pow 3)).mul rw)).sub ((((num O 74496).mul rL).mul (rn.pow 2)).mul rt)).sub ((((num O 168960).mul rL).mul (rn.pow 2)).mul rw)).add ((((num O 81408).mul rL).mul rn).mul rt)).add (((num O 64).mul (rn.pow 3)).mul (rt.pow 2))).add ((((num O 1856).mul (rn.pow 3)).mul rt).mul rw)).sub (((num O 768).mul (rn.pow 3)).mul (rw.pow 2))).sub (((num O 416).mul (rn.pow 2)).mul (rt.pow 2))).add ((((num O 9216).mul (rn.pow 2)).mul rt).mul rw)).add (((num O 134016).mul (rn.pow 2)).mul (rw.pow 2))).sub (((num O 5760).mul rn).mul (rt.pow 2))).sub ((((num O 70144).mul rn).mul rt).mul rw)).sub (((num O 258816).mul rn).mul (rw.pow 2))).sub ((num O 1792).mul (rt.pow 2))).sub (((num O 23424).mul rt).mul rw))

theorem constCRead {a b l p q r w : K} {a₀ b₀ l₀ p₀ q₀ r₀ w₀ : ResidueField O}
    (ra : Reduces O a a₀)
    (rb : Reduces O b b₀)
    (rl : Reduces O l l₀)
    (rp : Reduces O p p₀)
    (rq : Reduces O q q₀)
    (rr : Reduces O r r₀)
    (rw : Reduces O w w₀) (na : a₀≠0) :
    Reduces O (constC a b l p q r w) (constC a₀ b₀ l₀ p₀ q₀ r₀ w₀) := by
  simpa only [Nat.cast_ofNat] using
    (((((ra.mul rb).mul (((rb.mul rl).add ((num O 2).mul rp)).sub (num O 9))).sub (((num O 4).mul (rb.pow 2)).mul rr)).add ((((rb.mul rl).sub ((num O 4).mul rp)).add ((((num O 2).mul rb).mul rr).div ra na)).mul (rw.pow 2))).sub ((((num O 6).mul rb).mul rq).mul rw))

theorem constDRead {a b s l p q r w : K} {a₀ b₀ s₀ l₀ p₀ q₀ r₀ w₀ : ResidueField O}
    (ra : Reduces O a a₀)
    (rb : Reduces O b b₀)
    (rs : Reduces O s s₀)
    (rl : Reduces O l l₀)
    (rp : Reduces O p p₀)
    (rq : Reduces O q q₀)
    (rr : Reduces O r r₀)
    (rw : Reduces O w w₀) (na : a₀≠0) :
    Reduces O (constD a b s l p q r w) (constD a₀ b₀ s₀ l₀ p₀ q₀ r₀ w₀) := by
  simpa only [Nat.cast_ofNat] using
    ((((num O 2).mul rs).mul (((rb.mul rl).sub ((num O 4).mul rp)).add ((((num O 2).mul rb).mul rr).div ra na))).add ((((((num O 6).mul rs).mul rq).div ra na).sub ((num O 2).mul (rl.pow 2))).mul rw))

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
