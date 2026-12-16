import Poly86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

structure Equations86 {F : Type} [Field F] (a b w d p c f q z r M N L T e s : F) : Prop where
  P0 : eval86P0 a 1 d c f e = 0
  P1 : eval86P1 a 1 d p f q z e = 0
  P2 : eval86P2 a 1 d p f q z r M e s = 0
  P3 : eval86P3 a 1 d p f q z r M N L s = 0
  H0 : eval86H0 a 1 d p f q r e = 0
  H1 : eval86H1 a 1 d p z r N e = 0
  H2 : eval86H2 a 1 d p f q z r M N T s = 0
  G0 : eval86G0 a d p f q z r e s = 0
  G1 : eval86G1 a d p f q z r M N s = 0
  B0 : eval86B0 a b w 0 1 0 d p c f q z r M e 0 s = 0
  B1 : eval86B1 a 1 d p c f q z r M N L e s = 0

structure Tests86 : Prop where
  P0 : check86 2 2 (runCode (rem86 2 P81 face86P0)) = true
  P1 : check86 2 3 (runCode (rem86 2 P81.der face86P1)) = true
  P2 : check86 2 4 (runCode (rem86 2 P81.der.der face86P2)) = true
  P3 : check86 2 5 (runCode (rem86 2 P81.der.der.der face86P3)) = true
  H0 : check86 2 3 (runCode (rem86 2 H81 face86H0)) = true
  H1 : check86 2 4 (runCode (rem86 2 H81.der face86H1)) = true
  H2 : check86 2 5 (runCode (rem86 2 H81.der.der face86H2)) = true
  G0 : check86 2 4 (runCode (rem86 2 G81 face86G0)) = true
  G1 : check86 2 5 (runCode (rem86 2 G81.der face86G1)) = true
  B0 : check86 5 4 (runCode (rem86 5 syn81 face86B0)) = true
  B1 : check86 5 5 (runCode (rem86 5 syn81.der face86B1)) = true

end QSR.Integration.Ord.AxisField.Lower
