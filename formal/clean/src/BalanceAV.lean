import ThirdAV
import DefsBD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

open JointAR StationAV RawAP RawAU FourthAT ChainAW

open ExtraBD

theorem topC {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D)
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16)
    (nt : t≠0) (na : a≠0) (ns : s≠0) (sqS : s^2+4*a^2=0)
    (ej : J*s=a*(r5-4*lam)) {mc md : ResidueField O} (emc : Eigen h O η 0 mc) (emd : Eigen h O η 0 md)
    (g : Tangent69 h O η) {dM : ResidueField O}
    (dpm : Pair74 h O η 1 (RawAU.resP a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)) dM) :
    let x₀ := leadX 2 t w ξ L J
    let y₀ := leadY 2 t w ξ L J
    let m₀ := RawAP.resP 2 t w ξ L J H A C D
    let f₀ := RawAP.resH 2 t w ξ L J H A C D
    let a₂ := alpha 2 t w ξ L J H A C D
    let b₂ := beta 2 t w ξ L J H A C D+4*a₂
    let M₃ := RawAU.resP a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let H₃ := RawAU.resH a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let G₃ := RawAU.resG a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let zz := m₀/4+2^2*ξ*x₀
    let ww := s/(4*2)-s*w/t
    let d₂μ := dMu 2 t w L a₂ zz ww
    let d₂x := slopeX 2 t w ξ zz (-a₂*t) ww (moveR 2 ξ zz M₃) (2*a₂*L)
    let d₂g := dGap 2 t w (4*2^2*ξ) L a₂ zz ww M₃
    let d₁m := dirP 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁a := dirAlpha 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁b := dirBeta 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁k := dirK 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let dm₃ := ThirdAZ.md3 d₂μ a₂ (mu 2 t w L) d₁m x₀ m₀ dM M₃
    let q₃ := ThirdAZ.q3 H₃ dm₃ 2 M₃
    let B₃ := ThirdAZ.b3 G₃ b₂ a₂ x₀ (mu 2 t w L) y₀ m₀ M₃ (MixedAK.h0 2 t w L) f₀ H₃ 2 q₃
    let R₁ := 3*x₀*a₂-d₂x-d₁a
    let rB₀ := ExtraBD.rB 2 ξ x₀ y₀ a₂ b₂
    let rQ₀ := ExtraBD.rQ 2 ξ x₀ y₀ a₂ b₂
    let c₀ := (B₃-rB₀)/16
    let S₁ := q₃/4+2*x₀*(beta 2 t w ξ L J H A C D)-d₂g+a₂*(y₀-4*x₀)-rQ₀/4-d₁b
    Top h O η 3 c₀ ((-41*t^3/512)) (((65*J*t^2/16)+(-567*t^2*w/128))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁ rB₀ rQ₀ c₀ S₁
  convert (((topB co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej emc emd g dpm).sub ((((((((((((Eigen.lit h O η 4).neg).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 3)).mul ((Eigen.lit h O η 2).top)).sub (((Eigen.lit h O η 80).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 3))).add ((((Eigen.lit h O η 16).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)).mul (capY co et ew pξ eL eJ eH eA eC eD))).sub (((((Eigen.lit h O η 4).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)).mul (((Eigen.lit h O η 2).pow 3).top)).mul pξ)).add (((((Eigen.lit h O η 8).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)).mul (((Eigen.lit h O η 2).pow 2).top)).mul pξ)).sub ((((((Eigen.lit h O η 4).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul (((Eigen.lit h O η 2).pow 2).top)).mul pξ)).add (((((((((((Eigen.lit h O η 8).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (((Eigen.lit h O η 2).pow 2).top)).add ((((Eigen.lit h O η 80).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).add (((Eigen.lit h O η 224).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).sub ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 72).top).mul (capY co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 16).mul ((Eigen.lit h O η 2).pow 3)).top).mul pξ)).add ((((Eigen.lit h O η 80).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add ((((((((((Eigen.lit h O η 4).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).sub (((Eigen.lit h O η 72).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 16).top).mul (capY co et ew pξ eL eJ eH eA eC eD))).sub ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 3)).top).mul pξ)).add ((((Eigen.lit h O η 8).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))))).div (Eigen.lit h O η 16)) using 1 <;> try rfl
  all_goals push_cast <;> ring


theorem topS {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D)
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16)
    (nt : t≠0) (na : a≠0) (ns : s≠0) (sqS : s^2+4*a^2=0)
    (ej : J*s=a*(r5-4*lam)) {mc md : ResidueField O} (emc : Eigen h O η 0 mc) (emd : Eigen h O η 0 md)
    (g : Tangent69 h O η) {dM : ResidueField O}
    (dpm : Pair74 h O η 1 (RawAU.resP a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)) dM) :
    let x₀ := leadX 2 t w ξ L J
    let y₀ := leadY 2 t w ξ L J
    let m₀ := RawAP.resP 2 t w ξ L J H A C D
    let f₀ := RawAP.resH 2 t w ξ L J H A C D
    let a₂ := alpha 2 t w ξ L J H A C D
    let b₂ := beta 2 t w ξ L J H A C D+4*a₂
    let M₃ := RawAU.resP a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let H₃ := RawAU.resH a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let G₃ := RawAU.resG a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D)
    let zz := m₀/4+2^2*ξ*x₀
    let ww := s/(4*2)-s*w/t
    let d₂μ := dMu 2 t w L a₂ zz ww
    let d₂x := slopeX 2 t w ξ zz (-a₂*t) ww (moveR 2 ξ zz M₃) (2*a₂*L)
    let d₂g := dGap 2 t w (4*2^2*ξ) L a₂ zz ww M₃
    let d₁m := dirP 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁a := dirAlpha 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁b := dirBeta 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let d₁k := dirK 2 t w ξ L J H A C D (corrZ 2 t w ξ L) (-leadX 2 t w ξ L J*t) (corrW t w L A) (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) (2*leadX 2 t w ξ L J*L) (mc*(corrW t w L A)) (md*(corrW t w L A))
    let dm₃ := ThirdAZ.md3 d₂μ a₂ (mu 2 t w L) d₁m x₀ m₀ dM M₃
    let q₃ := ThirdAZ.q3 H₃ dm₃ 2 M₃
    let B₃ := ThirdAZ.b3 G₃ b₂ a₂ x₀ (mu 2 t w L) y₀ m₀ M₃ (MixedAK.h0 2 t w L) f₀ H₃ 2 q₃
    let R₁ := 3*x₀*a₂-d₂x-d₁a
    let rB₀ := ExtraBD.rB 2 ξ x₀ y₀ a₂ b₂
    let rQ₀ := ExtraBD.rQ 2 ξ x₀ y₀ a₂ b₂
    let c₀ := (B₃-rB₀)/16
    let S₁ := q₃/4+2*x₀*(beta 2 t w ξ L J H A C D)-d₂g+a₂*(y₀-4*x₀)-rQ₀/4-d₁b
    Top h O η 3 S₁ ((-71*t^3/128)) (((541*J*t^2/16)+(-4869*t^2*w/128))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁ rB₀ rQ₀ c₀ S₁
  convert (((((((topQ co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej emc emd g dpm).div (Eigen.lit h O η 4)).add ((((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capbeta co et ew pξ eL eJ eH eA eC eD))).sub (((((((((((Eigen.lit h O η 96).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (eL.top)).raise 3 (by decide)).add ((capalpha co et ew pξ eL eJ eH eA eC eD).mul (et.top))).sub ((((Eigen.lit h O η 13).top).mul (((es.div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub ((((es.mul ew).div et).top).up))).raise 3 (by decide))).add (((((((Eigen.lit h O η 5).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (et.top)).add ((((Eigen.lit h O η 30).top).mul (((es.div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub ((((es.mul ew).div et).top).up))).raise 3 (by decide))).sub (((Eigen.lit h O η 3).top).mul (rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej))).div (Eigen.lit h O η 2))).sub ((((((((Eigen.lit h O η 5).neg).mul et).top).add ((((Eigen.lit h O η 30).mul ew).top).up)).add (((Eigen.lit h O η 3).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div ((Eigen.lit h O η 2).pow 2))).add (((((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (et.top)).div ((Eigen.lit h O η 2).pow 2))).add (((((Eigen.lit h O η 8).mul et).top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div ((Eigen.lit h O η 2).pow 3)))).add ((capalpha co et ew pξ eL eJ eH eA eC eD).mul ((capY co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 4).top).mul (capX co et ew pξ eL eJ eH eA eC eD))))).sub (((((((Eigen.lit h O η 8).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 3)).sub (((((Eigen.lit h O η 4).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)).mul (((Eigen.lit h O η 2).pow 2).top)).mul pξ)).add ((((((((Eigen.lit h O η 8).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).sub (((Eigen.lit h O η 64).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 16).top).mul (capY co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 16).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add (((((Eigen.lit h O η 16).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).sub ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))))).div (Eigen.lit h O η 4))).sub (deltaBeta co et ew pξ eL eJ eH eA eC eD emc emd)) using 1 <;> try rfl
  all_goals push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
