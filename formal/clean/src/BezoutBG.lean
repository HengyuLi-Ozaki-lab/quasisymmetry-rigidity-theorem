import LinesBG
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

theorem proveBezBG (σ : ℕ → K) (p q x y z : Form65) (m : ℤ) (u : K)
    (val : z.eval σ=u)
    (test : zeroCheck (subHW1j (.add (.mul p x) (.mul q y)) (.mul (.lit m) z)).code=true) :
    p.eval σ * x.eval σ + q.eval σ * y.eval σ=(m:K)*u := by
  have v := exactBB test σ
  rw [subHW1j_eval,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,val] at v
  exact sub_eq_zero.mp v
noncomputable def bez21 : Form65 :=
    (.add (.lit (12491867698771137))
    (.mul (.atom 9) (.add (.lit (-148540116157777892))
    (.mul (.atom 9) (.add (.lit (925816966398682768))
    (.mul (.atom 9) (.add (.mul (.lit (1208542391404876800)) (.atom 9))
    (.lit (-1507287973720175040)))))))))

noncomputable def bez22 : Form65 :=
    (.add (.lit (1478153934505905))
    (.mul (.atom 9) (.add (.lit (-16146725279115788))
    (.mul (.atom 9) (.add (.mul (.lit (-75533899462804800)) (.atom 9))
    (.lit (80153321885812240)))))))


noncomputable def certbez2 : Form65 :=
  subHW1j (.add (.mul bez21 (minorBG lineB lineC)) (.mul bez22 (minorBG lineB lineF)))
    (.mul (.lit 1066928716252531990072557607845888) (.mul (.mul (.atom 9) (powHW1j (.atom 2) 2)) (powHW1j (.atom 14) 6)))
theorem okbez2 : zeroCheck certbez2.code=true := by decide +kernel

theorem bez2BG (σ : ℕ → K) :
    bez21.eval σ * (minorBG lineB lineC).eval σ + bez22.eval σ * (minorBG lineB lineF).eval σ =
      ((1066928716252531990072557607845888:ℤ):K)*(σ 9 * σ 2^2 * σ 14^6) := by
  exact proveBezBG σ bez21 bez22 (minorBG lineB lineC) (minorBG lineB lineF) (.mul (.mul (.atom 9) (powHW1j (.atom 2) 2)) (powHW1j (.atom 14) 6)) 1066928716252531990072557607845888 _
    (by simp only [subHW1j_eval,mul_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,Int.cast_one,Int.cast_ofNat])
    okbez2
noncomputable def bez31 : Form65 :=
    (.add (.lit (-1168224013676041463014652594563848))
    (.mul (.atom 9) (.add (.lit (35592749349281736394825012736997584))
    (.mul (.atom 9) (.add (.lit (-804461075235265983224108247967234176))
    (.mul (.atom 9) (.add (.lit (6053030147197944043481569863594184704))
    (.mul (.atom 9) (.add (.lit (-10596670364030629062387738205442398208))
    (.mul (.atom 9) (.add (.lit (-34848873695976510779259517745595043840))
    (.mul (.atom 9) (.add (.mul (.lit (-70649213180406960263034225761898725376)) (.atom 9))
    (.lit (115388309158267617486898025368385126400)))))))))))))))

noncomputable def bez32 : Form65 :=
    (.add (.lit (-17547004414714806865592907668379))
    (.mul (.atom 9) (.add (.lit (512428105372715031583422793704666))
    (.mul (.atom 9) (.add (.lit (-11842518136200667347352538454453936))
    (.mul (.atom 9) (.add (.lit (100518923433993636983463815465220480))
    (.mul (.atom 9) (.add (.lit (-299970428551836927190856550549615360))
    (.mul (.atom 9) (.add (.mul (.lit (271148777640056214951822244305801216)) (.atom 9))
    (.lit (175315858150022748676426580469382656)))))))))))))


noncomputable def certbez3 : Form65 :=
  subHW1j (.add (.mul bez31 (detBG lineB lineC lineF)) (.mul bez32 (detBG lineB lineC lineE)))
    (.mul (.lit 139405868404707173575576195809401303903079793734763407212544) (.mul (.mul (.mul (.mul (powHW1j (.atom 9) 3) (powHW1j (.atom 2) 3)) (powHW1j (.atom 14) 9)) (.atom 13)) (subHW1j (.mul (.lit 4) (.atom 9)) (.lit 1))))
theorem okbez3 : zeroCheck certbez3.code=true := by decide +kernel

theorem bez3BG (σ : ℕ → K) :
    bez31.eval σ * (detBG lineB lineC lineF).eval σ + bez32.eval σ * (detBG lineB lineC lineE).eval σ =
      ((139405868404707173575576195809401303903079793734763407212544:ℤ):K)*(σ 9^3 * σ 2^3 * σ 14^9 * σ 13 * (4*σ 9-1)) := by
  exact proveBezBG σ bez31 bez32 (detBG lineB lineC lineF) (detBG lineB lineC lineE) (.mul (.mul (.mul (.mul (powHW1j (.atom 9) 3) (powHW1j (.atom 2) 3)) (powHW1j (.atom 14) 9)) (.atom 13)) (subHW1j (.mul (.lit 4) (.atom 9)) (.lit 1))) 139405868404707173575576195809401303903079793734763407212544 _
    (by simp only [subHW1j_eval,mul_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,Int.cast_one,Int.cast_ofNat])
    okbez3

end QSR.Integration.Ord.AxisField.Lower.OriginAS
