import MaskAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000

noncomputable def mapForm (f : ℕ → Form65) : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) Form65.lit f (fun _ _ a b => .add a b) (fun _ _ a b => .mul a b)

theorem evalMap (f : ℕ → Form65) (P : Form65) (σ : ℕ → K) :
    (mapForm f P).eval σ=P.eval (fun j => (f j).eval σ) := by
  induction P with
  | lit z => rfl
  | atom j => rfl
  | add a b ha hb =>
    change (mapForm f a).eval σ + (mapForm f b).eval σ = _
    rw [ha,hb];rfl
  | mul a b ha hb =>
    change (mapForm f a).eval σ * (mapForm f b).eval σ = _
    rw [ha,hb];rfl

noncomputable def wt (j : ℕ) : ℕ :=
  if j=10 ∨ j=13 then 1 else if j=9 ∨ j=11 ∨ j=12 ∨ j=15 ∨ j=16 ∨ j=17 then 2 else 0

noncomputable def substJet (j : ℕ) : Form65 :=
  if j=9 then (.mul (.mul (.lit (2)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 9) (.atom 14)))) else
  if j=10 then (.add (.mul (.lit (1)) (.atom 10))
    (.lit (-2))) else
  if j=11 then (.add (.add (.mul (.lit (2)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-6)) (.atom 10)))
    (.add (.mul (.lit (1)) (.atom 11))
    (.lit (8)))) else
  if j=12 then (.add (.add (.mul (.lit (6)) (powHW1j (.atom 10) 3))
    (.add (.mul (.lit (-22)) (powHW1j (.atom 10) 2))
    (.mul (.lit (7)) (.mul (.atom 10) (.atom 11)))))
    (.add (.add (.mul (.lit (48)) (.atom 10))
    (.mul (.lit (-12)) (.atom 11)))
    (.add (.mul (.lit (1)) (.atom 15))
    (.lit (-48))))) else
  if j=13 then (.mul (.lit (4)) (.atom 13)) else
  if j=15 then (.lit (1)) else
  if j=16 then (.add (.add (.mul (.mul (.lit (2)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (-1)) (.atom 10)))
    (.add (.mul (.lit (-1)) (.atom 12))
    (.lit (2)))) else
  if j=17 then (.add (.add (.add (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (8)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (1)) (.mul (.atom 10) (.atom 12)))))
    (.add (.add (.mul (.lit (-2)) (.atom 10))
    (.mul (.lit (-1)) (.atom 11)))
    (.add (.mul (.lit (1)) (powHW1j (.atom 12) 2))
    (.add (.mul (.lit (-2)) (.atom 12))
    (.mul (.lit (-1)) (.atom 16)))))) else
  if j=18 then (.add (.add (.add (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 11) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 12) 2) (.mul (.atom 13) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 13) (.mul (.atom 14) (.atom 16)))))
    (.add (.mul (.lit (1)) (.mul (powHW1j (.atom 10) 2) (.atom 12)))
    (.mul (.lit (-2)) (powHW1j (.atom 10) 2)))))
    (.add (.add (.mul (.lit (-1)) (.mul (.atom 10) (.atom 11)))
    (.add (.mul (.lit (2)) (.mul (.atom 11) (.atom 12)))
    (.mul (.lit (-1)) (powHW1j (.atom 12) 3))))
    (.add (.add (.mul (.lit (3)) (.mul (.atom 12) (.atom 16)))
    (.mul (.lit (4)) (.atom 12)))
    (.add (.mul (.lit (-1)) (.atom 15))
    (.mul (.lit (-1)) (.atom 17)))))) else
  .atom j

noncomputable def velocity (j : ℕ) : Form65 :=
  if j=1 then (.mul (.mul (.lit (8)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 13)) (.mul (.atom 14) (.atom 19)))) else
  if j=9 then (.add (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 9) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.lit (-1)) (.mul (.atom 9) (.atom 10)))
    (.mul (.lit (-1)) (.mul (.atom 9) (.atom 12))))) else
  if j=10 then (.add (.mul (.lit (2)) (.atom 10))
    (.mul (.lit (1)) (.atom 11))) else
  if j=11 then (.mul (.lit (1)) (.atom 15)) else
  if j=12 then (.mul (.lit (1)) (.atom 16)) else
  if j=13 then (.add (.add (.mul (.mul (.lit (-2)) (.atom 0)) (.mul (.atom 2) (.mul (powHW1j (.atom 13) 2) (.atom 14))))
    (.mul (.lit (1)) (.mul (.atom 10) (.atom 13))))
    (.add (.mul (.lit (1)) (.mul (.atom 12) (.atom 13)))
    (.mul (.lit (-2)) (.atom 13)))) else
  if j=14 then (.add (.mul (.lit (-1)) (.mul (.atom 10) (.atom 14)))
    (.mul (.lit (4)) (.atom 14))) else
  if j=16 then (.mul (.lit (1)) (.atom 17)) else
  .lit 0

noncomputable def rowmSol : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit (40)) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 2) (.atom 9)) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (-1024)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 13) 2))))
    (.mul (.mul (.lit (-6)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (powHW1j (.atom 14) 2))))))
    (.add (.add (.mul (.mul (.lit (12)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 9) (.mul (.atom 13) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (40)) (.mul (.atom 1) (powHW1j (.atom 2) 2))) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-4)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3)))))))
    (.add (.add (.mul (.mul (.lit (1)) (.atom 9)) (.mul (powHW1j (.atom 10) 2) (.atom 14)))
    (.add (.mul (.mul (.lit (-4)) (.atom 9)) (.mul (.atom 10) (.atom 14)))
    (.mul (.mul (.lit (-1)) (.atom 9)) (.mul (.atom 11) (.atom 14)))))
    (.add (.add (.mul (.mul (.lit (-8)) (.atom 9)) (.mul (.atom 12) (.atom 14)))
    (.mul (.lit (-1)) (.mul (.atom 10) (.atom 12))))
    (.add (.mul (.lit (1)) (powHW1j (.atom 12) 2))
    (.mul (.lit (4)) (.atom 12))))))

noncomputable def rowqSol : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (-40)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (52)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (powHW1j (.atom 14) 2)))))
    (.add (.mul (.mul (.lit (-64)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 9) (.mul (.atom 13) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 11) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (32)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3)))))
    (.add (.mul (.mul (.lit (-10)) (.atom 9)) (.mul (powHW1j (.atom 10) 2) (.atom 14)))
    (.mul (.mul (.lit (20)) (.atom 9)) (.mul (.atom 10) (.atom 14))))))
    (.add (.add (.add (.mul (.mul (.lit (8)) (.atom 9)) (.mul (.atom 11) (.atom 14)))
    (.mul (.mul (.lit (48)) (.atom 9)) (.mul (.atom 12) (.atom 14))))
    (.add (.mul (.lit (-2)) (powHW1j (.atom 10) 3))
    (.mul (.lit (2)) (.mul (powHW1j (.atom 10) 2) (.atom 12)))))
    (.add (.add (.mul (.lit (-4)) (.mul (.atom 10) (.atom 11)))
    (.mul (.lit (-2)) (.mul (.atom 10) (.atom 12))))
    (.add (.mul (.lit (2)) (.mul (.atom 11) (.atom 12)))
    (.mul (.lit (4)) (.atom 11))))))

noncomputable def rowySol : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (384)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (-360)) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 2) (.atom 9)) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (2304)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 13) 2))))))
    (.add (.add (.mul (.mul (.lit (8)) (.mul (.atom 0) (powHW1j (.atom 2) 3))) (.mul (.atom 10) (.mul (powHW1j (.atom 13) 3) (powHW1j (.atom 14) 3))))
    (.mul (.mul (.lit (192)) (.mul (.atom 0) (powHW1j (.atom 2) 2))) (.mul (.mul (.atom 4) (.atom 9)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))))
    (.add (.mul (.mul (.lit (-48)) (.mul (.atom 0) (powHW1j (.atom 2) 2))) (.mul (.mul (.atom 5) (.atom 9)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-77)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (powHW1j (.atom 14) 2)))))))
    (.add (.add (.mul (.mul (.lit (12)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 9) (.mul (.atom 13) (powHW1j (.atom 14) 2))))
    (.add (.mul (.mul (.lit (-13)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 3) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (9)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (57)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 10) (.atom 12)) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-6)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (-18)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (48)) (.mul (.atom 1) (powHW1j (.atom 2) 2))) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))))))
    (.add (.add (.add (.mul (.mul (.lit (-44)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3))))
    (.add (.mul (.mul (.lit (-18)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 10) 2) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (6)) (powHW1j (.atom 2) 2)) (.mul (.atom 10) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))))
    (.add (.add (.mul (.mul (.lit (24)) (powHW1j (.atom 2) 2)) (.mul (.atom 12) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-24)) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (20)) (.atom 9)) (.mul (powHW1j (.atom 10) 2) (.atom 14)))
    (.mul (.mul (.lit (-6)) (.atom 9)) (.mul (.atom 10) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (-3)) (.atom 9)) (.mul (.atom 12) (.atom 14)))
    (.add (.mul (.lit (3)) (powHW1j (.atom 10) 4))
    (.mul (.lit (-3)) (powHW1j (.atom 10) 3))))
    (.add (.add (.mul (.lit (-28)) (.mul (powHW1j (.atom 10) 2) (.atom 12)))
    (.mul (.lit (24)) (.mul (.atom 10) (.atom 12))))
    (.add (.mul (.lit (24)) (powHW1j (.atom 12) 2))
    (.mul (.lit (-18)) (.atom 12)))))))

noncomputable def rowcone : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (powHW1j (.atom 2) 3))) (.mul (.atom 10) (.mul (powHW1j (.atom 13) 3) (powHW1j (.atom 14) 3))))
    (.mul (.mul (.lit (40)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 10)) (.mul (.atom 13) (powHW1j (.atom 14) 2)))))
    (.add (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 3) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (-24)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 10) (.atom 12)) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (16)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3)))))))
    (.add (.add (.mul (.mul (.lit (6)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 10) 2) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.add (.mul (.mul (.lit (-12)) (powHW1j (.atom 2) 2)) (.mul (.atom 12) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))
    (.mul (.mul (.lit (-16)) (.atom 9)) (.mul (powHW1j (.atom 10) 2) (.atom 14)))))
    (.add (.mul (.mul (.lit (60)) (.atom 9)) (.mul (.atom 12) (.atom 14)))
    (.add (.mul (.lit (8)) (.mul (powHW1j (.atom 10) 2) (.atom 12)))
    (.mul (.lit (-30)) (powHW1j (.atom 12) 2))))))

noncomputable def rowMP : Form65 :=
    (.add (.mul (.lit (-4)) (.mul (.atom 9) (.atom 14)))
    (.lit (-4)))

noncomputable def rowHD : Form65 :=
    (.lit (4))

noncomputable def rowHM : Form65 :=
    (.add (.add (.mul (.mul (.lit (8)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (-32)) (.mul (.atom 9) (.atom 14))))
    (.add (.mul (.lit (-4)) (.atom 12))
    (.lit (16))))

noncomputable def rowHQ : Form65 :=
    (.add (.mul (.lit (-4)) (.mul (.atom 9) (.atom 14)))
    (.lit (8)))

noncomputable def rowGD : Form65 :=
    (.add (.mul (.lit (-256)) (.mul (.atom 9) (.atom 14)))
    (.add (.mul (.lit (-24)) (.atom 10))
    (.lit (-160))))

noncomputable def rowGM : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit (-48)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-320)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.lit (-72)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-72)) (powHW1j (.atom 10) 2))))
    (.add (.add (.mul (.lit (40)) (.atom 10))
    (.mul (.lit (-48)) (.atom 11)))
    (.add (.mul (.lit (160)) (.atom 12))
    (.lit (88)))))

noncomputable def rowGQ : Form65 :=
    (.add (.add (.mul (.mul (.lit (48)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (-192)) (.mul (.atom 9) (.atom 14))))
    (.add (.mul (.lit (-48)) (.atom 10))
    (.add (.mul (.lit (-24)) (.atom 12))
    (.lit (-96)))))

noncomputable def rowGY : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit (144)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-288)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (96)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))
    (.mul (.lit (144)) (.mul (.atom 9) (.atom 14)))))
    (.add (.add (.mul (.lit (-96)) (powHW1j (.atom 10) 2))
    (.mul (.lit (240)) (.atom 10)))
    (.add (.mul (.lit (-48)) (.atom 11))
    (.add (.mul (.lit (384)) (.atom 12))
    (.lit (288))))))

noncomputable def rowCM : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit (57)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-18)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (24)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))
    (.mul (.lit (-3)) (.mul (.atom 9) (.atom 14)))))
    (.add (.add (.mul (.lit (-28)) (powHW1j (.atom 10) 2))
    (.mul (.lit (24)) (.atom 10)))
    (.add (.mul (.lit (48)) (.atom 12))
    (.lit (-18)))))

noncomputable def rowCY : Form65 :=
    (.add (.add (.mul (.mul (.lit (6)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (2)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))
    (.mul (.lit (-4)) (.mul (.atom 9) (.atom 14)))))
    (.add (.add (.mul (.lit (-3)) (powHW1j (.atom 10) 2))
    (.mul (.lit (4)) (.atom 10)))
    (.add (.mul (.lit (6)) (.atom 12))
    (.lit (-4)))))

noncomputable def deltaM : Form65 :=
    (subHW1j (.atom 16) rowmSol)

noncomputable def deltaD : Form65 :=
    (subHW1j (.atom 17) (diff131 velocity rowmSol))

noncomputable def deltaQ : Form65 :=
    (subHW1j (.atom 15) rowqSol)

noncomputable def deltaY : Form65 :=
    (subHW1j (.mul (.lit 3) (.atom 11)) rowySol)

noncomputable def balanceC : Form65 :=
    (subHW1j (subHW1j (subHW1j (subHW1j (diff131 velocity rowySol) (.mul (.lit 3) rowqSol)) (.mul rowCM deltaM)) (.mul rowCY deltaY)) rowcone)

noncomputable def factorP : Form65 :=
    (.mul (.mul (.lit (4)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 2) 2) (.mul (.atom 9) (powHW1j (.atom 14) 2))))

noncomputable def sumP : Form65 :=
    (.mul rowMP deltaM)

noncomputable def balanceP : Form65 :=
    (subHW1j (mapForm substJet scaledRawP) (.mul factorP sumP))

noncomputable def factorH : Form65 :=
    (.mul (.mul (.lit (12)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 14) 2))))

noncomputable def sumH : Form65 :=
    (.add (.mul rowHD deltaD)
    (.add (.mul rowHM deltaM)
    (.mul rowHQ deltaQ)))

noncomputable def balanceH : Form65 :=
    (subHW1j (mapForm substJet scaledRawH) (.mul factorH sumH))

noncomputable def factorG : Form65 :=
    (.mul (.mul (.lit (8)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 2) 4) (.mul (.atom 9) (powHW1j (.atom 14) 2))))

noncomputable def sumG : Form65 :=
    (.add (.add (.mul (.lit 3) (.mul rowGD deltaD))
    (.mul (.lit 3) (.mul rowGM deltaM)))
    (.add (.mul (.lit 3) (.mul rowGQ deltaQ))
    (.mul rowGY deltaY)))

noncomputable def balanceG : Form65 :=
    (subHW1j (.mul (.lit 3) (mapForm substJet scaledRawG)) (.mul factorG sumG))


end QSR.Integration.Ord.AxisField.Lower.OriginAS
