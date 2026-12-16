import InputAV
import ExcludeAV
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


theorem incomingFalse {t w ξ dM : ResidueField O} (co : ConstantsIn O) (r : Remaining)
    (σ : ℂ) (g : Tangent69 h O η) (nt : t≠0) (nw : w≠0)
    (dt : Pair74 h O η 1 t (4*t)) (dw : Pair74 h O η 1 w 0)
    (ns : putConstant co σ ≠ 0) (sq : σ^2= -4*(m.a:ℂ)^2)
    (eq : 4*2^2*ξ=2*t-8*w-32*(putConstant co σ/t^2)) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let lam := putConstant co (m.lam:ℂ)
    let r5 := putConstant co (r.K₀:ℂ)
    let r6 := putConstant co (r.p₂ 0:ℂ)
    let r7 := putConstant co (r.p₂ 1:ℂ)
    let r8 := putConstant co (r.p₂ 2:ℂ)
    let s := putConstant co (σ:ℂ)
    let r9 := putConstant co (r.m₂ 0:ℂ)
    let r10 := putConstant co (r.m₂ 1:ℂ)
    let r11 := putConstant co (r.m₂ 2:ℂ)
    let r12 := putConstant co (r.f₃ 0:ℂ)
    let r13 := putConstant co (r.f₃ 1:ℂ)
    let r14 := putConstant co (r.f₃ 2:ℂ)
    let r15 := putConstant co (r.f₃ 3:ℂ)
    let r16 := putConstant co (r.n₂:ℂ)
    let L := s/t^2
    let J := a*(r5-4*lam)/s
    let H := a*lam/s
    let A := a*b
    let C := RawAP.constC a b lam r6 r7 r8 w
    let D := RawAP.constD a b s lam r6 r7 r8 w
    let mc := 2*(b*lam-4*r6+2*b*r8/a)*w-6*b*r7
    let md := 6*s*r7/a-2*lam^2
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
    Pair74 h O η 1 M₃ dM →
    ¬ PivotBC.Pinned h O η (centre h σ) (corrZ 2 t w ξ L) c₀ R₁ S₁ d₁k (3*t*w/16) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro a b lam r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 L J H A C D mc md x₀ y₀ m₀ f₀ a₂ b₂ M₃ H₃ G₃ zz ww d₂μ d₂x d₂g d₁m d₁a d₁b d₁k dm₃ q₃ B₃ R₁ rB₀ rQ₀ c₀ S₁ dpm
  have et : Eigen h O η 1 t := by simpa only [Eigen, Int.cast_one, mul_one] using dt
  have ew := Eigen.cst dw
  have ea := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (m.a:ℂ))
  have eb := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (m.b:ℂ))
  have elam := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (m.lam:ℂ))
  have er5 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.K₀:ℂ))
  have er6 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.p₂ 0:ℂ))
  have er7 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.p₂ 1:ℂ))
  have er8 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.p₂ 2:ℂ))
  have es := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (σ:ℂ))
  have er9 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.m₂ 0:ℂ))
  have er10 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.m₂ 1:ℂ))
  have er11 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.m₂ 2:ℂ))
  have er12 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.f₃ 0:ℂ))
  have er13 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.f₃ 1:ℂ))
  have er14 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.f₃ 2:ℂ))
  have er15 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.f₃ 3:ℂ))
  have er16 := Eigen.cst (Pair74.cst (h:=h) (η:=η) co (r.n₂:ℂ))
  have eL : Eigen h O η (-2) L := es.div (et.pow 2)
  have pξ := incoming co et ew eL eq
  obtain ⟨dJ,dH,dA,dC,dD⟩ := JointAR.constants co dw (m.a:ℂ) (m.b:ℂ) σ (m.lam:ℂ)
    (r.K₀:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ)
  have eJ := Eigen.cst dJ
  have eH := Eigen.cst dH
  have eA := Eigen.cst dA
  have eC := Eigen.cst dC
  have eD := Eigen.cst dD
  obtain ⟨emc,emd⟩ := slopeInputs ea eb es elam er6 er7 er8 ew
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sqS : s^2+4*a^2=0 := by
    dsimp only [s,a]
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  have ej : J*s=a*(r5-4*lam) := div_mul_cancel₀ _ ns
  exact EulerAV.exclude (z:=centre h σ) co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16 nt na ns sqS ej emc emd g dpm nw

end QSR.Integration.Ord.AxisField.Lower.EulerAV
