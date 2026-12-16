import QuadBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

structure LinearBG where
  j : Form65
  k : Form65
  q : Form65

noncomputable def LinearBG.val (p : LinearBG) : Form65 :=
  .add (.add (.mul p.j (.atom 11)) (.mul p.k (.atom 12))) (.mul p.q (powHW1j (.atom 10) 2))

noncomputable def minorBG (p q : LinearBG) : Form65 :=
  subHW1j (.mul p.j q.k) (.mul q.j p.k)

noncomputable def detBG (p q r : LinearBG) : Form65 :=
  .add (subHW1j (.mul (minorBG p q) r.q) (.mul (minorBG p r) q.q)) (.mul (minorBG q r) p.q)


end QSR.Integration.Ord.AxisField.Lower.OriginAS
