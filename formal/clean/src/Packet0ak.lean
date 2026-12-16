import Terms0ak
import Project0ak

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

structure Packet where
  p : Term55
  a : Term55
  b : Term55
  out : Term55

noncomputable def Packet.paired (x : Packet) : ShearGd.Dual :=
  (via plug x.p).plus (headPair x.a x.b)
noncomputable def Packet.test (x : Packet) : Bool :=
  legal keep x.p && (fitsAt 3 10 x.paired.re && (fitsAt 3 10 x.paired.im &&
    zeroCheck ((runCode x.out).plus (atRow 3 10 x.paired).neg)))
noncomputable def Packet.combine (x y : Packet) : Packet :=
  ⟨.add x.p y.p, .add x.a y.a, .add x.b y.b, .add x.out y.out⟩
noncomputable def Packet.full (x : Packet) : Bool :=
  zeroCheck ((runCode sourceF).plus (runCode x.p).neg) && (zeroCheck (runCode x.a) &&
   (zeroCheck (runCode x.b) && zeroCheck ((runCode target).plus (runCode x.out).neg)))

end QSR.Integration.Ord.AxisField.Lower.Four0ak
