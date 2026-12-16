import Code0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open PackT
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

noncomputable def aMc : Term55 := (.sub (.div (.mul (.neg (.lit 2077)) (.atom 5)) (.lit 74844)) (.div (.lit 588059) (.lit 402361344)))
noncomputable def aUc : Term55 := (.add (.sub (.add (.add (.div (.mul (.lit 683) (.atom 4)) (.lit 40320)) (.div (.pow (.atom 5) 2) (.lit 45))) (.div (.mul (.lit 1907) (.atom 5)) (.lit 51840))) (.div (.mul (.lit 2201) aMc) (.lit 5184))) (.div (.lit 14221541) (.lit 975421440)))
noncomputable def aXc : Term55 := (.div (.lit 52) (.lit 9))
noncomputable def aTc : Term55 := (.div (.neg (.lit 11)) (.lit 24))
noncomputable def aMap (i : ℕ) : Term55 :=
  if i=0 then aMc else if i=1 then aUc else if i=2 then aXc else if i=3 then aTc else .atom i

noncomputable def bMc : Term55 := (.div (.mul (.sub (.mul (.neg (.lit 6336376263360)) (.atom 5)) (.lit 23536610224465)) (.add (.mul (.lit 7694425996016320) (.atom 5)) (.lit 92323091735843783))) (.lit 1129917517852406580844382015488))
noncomputable def bUc : Term55 := (.add (.sub (.sub (.add (.sub (.div (.mul (.mul (.lit 157) (.atom 4)) (.atom 5)) (.lit 7210)) (.div (.mul (.lit 785800691143) (.atom 4)) (.lit 4476753832320))) (.div (.mul (.lit 13659885721) (.pow (.atom 5) 2)) (.lit 365239395444))) (.div (.mul (.lit 3047095068273840883) (.atom 5)) (.lit 3149728123108658784))) (.div (.mul (.lit 23424831751429) bMc) (.lit 1146921441600))) (.div (.lit 66261517940657236853496243559) (.lit 8691975617748663253535047680)))
noncomputable def bXc : Term55 := (.div (.neg (.lit 7796)) (.lit 583))
noncomputable def bTc : Term55 := (.div (.lit 66337401) (.lit 8623736))
noncomputable def bMap (i : ℕ) : Term55 :=
  if i=0 then bMc else if i=1 then bUc else if i=2 then bXc else if i=3 then bTc else .atom i


end QSR.Integration.Ord.AxisField.Lower.Labels0au
