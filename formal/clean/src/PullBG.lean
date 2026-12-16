import DataBG
import TestPBG
import TestHBG
import TestGBG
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R : K}
variable {σ : ℕ → K}

theorem SourceBG.pullP (a : SourceBG h O η ρ σ) :
    Tiny134 O ((ρ^2)^5) (sum10P.eval σ) := by
  let c := a.stage
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : σ 14*factorP.eval σ=σ 9*(((4:K)*σ 0^2*σ 2^2)*σ 14^3) := by
    simp only [factorP,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := a.pull (r:=rawPBG) (f:=factorP) (t:=tape10P) 1 a.p check10P fac
    ((((CubicI.num O 4).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  change Tiny134 O ((ρ^2)^5) (combo10P.eval σ) at out
  rwa [combo10P,add_evalHW1j,a.sh.clear10P,add_zero] at out

theorem SourceBG.pullH (a : SourceBG h O η ρ σ) :
    Tiny134 O ((ρ^2)^5) (sum10H.eval σ) := by
  let c := a.stage
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : σ 14*factorH.eval σ=σ 9*(((12:K)*σ 0^1*σ 2^3)*σ 14^3) := by
    simp only [factorH,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := a.pull (r:=rawHBG) (f:=factorH) (t:=tape10H) 12 a.hrow check10H fac
    ((((CubicI.num O 12).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  change Tiny134 O ((ρ^2)^5) (combo10H.eval σ) at out
  rwa [combo10H,add_evalHW1j,a.sh.clear10H,add_zero] at out

theorem SourceBG.pullG (a : SourceBG h O η ρ σ) :
    Tiny134 O ((ρ^2)^5) (sum10G.eval σ) := by
  let c := a.stage
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : σ 14*factorG.eval σ=σ 9*(((8:K)*σ 0^2*σ 2^4)*σ 14^3) := by
    simp only [factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := a.pull (r:=rawGBG) (f:=factorG) (t:=tape10G) 11337408 a.g check10G fac
    ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  change Tiny134 O ((ρ^2)^5) (combo10G.eval σ) at out
  rwa [combo10G,add_evalHW1j,a.sh.clear10G,add_zero] at out

theorem pivot10MP (c : Stage O R σ) :
    Reduces O (tenMP.eval σ) (-4) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=tenMP) (-4) (by decide +kernel)

theorem pivot10HQ (c : Stage O R σ) :
    Reduces O (tenHQ.eval σ) (8) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=tenHQ) (8) (by decide +kernel)

theorem pivot10GY (c : Stage O R σ) :
    Reduces O (tenGY.eval σ) (23328) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=tenGY) (23328) (by decide +kernel)

end QSR.Integration.Ord.AxisField.Lower.OriginAS
