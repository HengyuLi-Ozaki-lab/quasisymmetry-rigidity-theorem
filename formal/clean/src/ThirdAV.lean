import RawPAV
import RawHAV
import RawGAV
import DeltaKAV
import DeltaPAV
import DeltaAlphaAV
import DeltaBetaAV
import DefsAZ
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



theorem topDM {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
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
    Top h O η 3 dm₃ ((-21*t^3/8)) (((-29*J*t^2/2)+(143*t^2*w/4))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁
  convert ((((((((((((((Eigen.lit h O η 128).neg).top).mul ((((((Eigen.lit h O η 2).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (eL.top)).mul ((Eigen.lit h O η 2).top)).add ((eL.top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))))).raise 3 (by decide)).add (((capalpha co et ew pξ eL eJ eH eA eC eD).mul (et.top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 6)).top))).sub ((et.top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))))).add (((((es.div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub ((((es.mul ew).div et).top).up)).mul ((((Eigen.lit h O η 10).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 20)).top)).raise 3 (by decide))).add (((((Eigen.lit h O η 10).mul ew).top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).up)).sub ((capalpha co et ew pξ eL eJ eH eA eC eD).mul (capmu co et ew pξ eL eJ eH eA eC eD))).add (deltaP co et ew pξ eL eJ eH eA eC eD emc emd)).sub ((((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (caprP co et ew pξ eL eJ eH eA eC eD))).add ((rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej).deriv co g dpm)).add (((Eigen.lit h O η 6).top).mul (rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej))) using 1 <;> try rfl
  all_goals push_cast <;> ring


theorem topQ {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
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
    Top h O η 3 q₃ ((-31*t^3/32)) (((-3*J*t^2/4)+(303*t^2*w/32))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁
  convert ((((rawH co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej).add (topDM co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej emc emd g dpm)).add ((((Eigen.lit h O η 2).add (Eigen.lit h O η 4)).top).mul (rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej))).div (Eigen.lit h O η 2)) using 1 <;> try rfl
  all_goals push_cast <;> ring


theorem topB {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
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
    Top h O η 3 B₃ ((-5*t^3/32)) (((108*J*t^2)+(-679*t^2*w/8))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁
  convert ((((((((((rawG co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej).neg).add ((((((Eigen.lit h O η 12).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))).sub (((Eigen.lit h O η 58).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 18).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2))).mul (capmu co et ew pξ eL eJ eH eA eC eD))).add (((((Eigen.lit h O η 12).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 58).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).mul (caprP co et ew pξ eL eJ eH eA eC eD))).sub (((Eigen.lit h O η 182).top).mul (rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej))).sub ((((Eigen.lit h O η 6).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (caph0 co et ew pξ eL eJ eH eA eC eD))).sub ((((Eigen.lit h O η 6).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (caprH co et ew pξ eL eJ eH eA eC eD))).sub (((Eigen.lit h O η 40).top).mul (rawH co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej))).add (((((Eigen.lit h O η 6).mul (Eigen.lit h O η 2)).add (Eigen.lit h O η 56)).top).mul (topQ co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej emc emd g dpm))).div (Eigen.lit h O η 6)) using 1 <;> try rfl
  all_goals push_cast <;> ring


theorem topR {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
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
    Top h O η 3 R₁ ((3*t^3/16)) (((-101*J*t^2/16)+(441*t^2*w/64))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁
  convert ((((((Eigen.lit h O η 3).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).sub (((((((((((((Eigen.lit h O η 48).neg).top).mul ((((Eigen.lit h O η 2).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul (eL.top))).raise 3 (by decide)).sub (((capalpha co et ew pξ eL eJ eH eA eC eD).neg).mul (et.top))).add ((((Eigen.lit h O η 13).top).mul (((es.div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub ((((es.mul ew).div et).top).up))).raise 3 (by decide))).add (((((Eigen.lit h O η 3).top).mul (((capalpha co et ew pξ eL eJ eH eA eC eD).neg).mul (et.top))).sub ((((Eigen.lit h O η 30).top).mul (((es.div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub ((((es.mul ew).div et).top).up))).raise 3 (by decide))).div (Eigen.lit h O η 2))).sub ((((((Eigen.lit h O η 3).mul et).top).sub ((((Eigen.lit h O η 30).mul ew).top).up)).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div ((Eigen.lit h O η 2).pow 2))).add ((((Eigen.lit h O η 4).top).mul (((capalpha co et ew pξ eL eJ eH eA eC eD).neg).mul (et.top))).div ((Eigen.lit h O η 2).pow 2))).sub (((((Eigen.lit h O η 8).mul et).top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div ((Eigen.lit h O η 2).pow 3))).div (Eigen.lit h O η 2)).sub (((Eigen.lit h O η 6).top).mul (((((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).mul pξ).add (((Eigen.lit h O η 2).top).mul (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((caprP co et ew pξ eL eJ eH eA eC eD).div (Eigen.lit h O η 4)).add (((((Eigen.lit h O η 2).pow 2).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 2)).sub ((rawP co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej).div ((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2))))))))).sub (deltaAlpha co et ew pξ eL eJ eH eA eC eD emc emd)) using 1 <;> try rfl
  all_goals push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
