import RankBH
import TestGBH
import TestBBH
import TestCBH
import TestFBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {v u : ℕ → K}

structure Profiles (O : ValuationSubring K) (θ : K) (v u : ℕ → K) : Prop where
  e0 : v 0=u 0
  e1 : v 1=u 1
  e2 : v 2=u 2
  e4 : v 4=u 4
  et : v 14=u 14
  rw : ∃ w, Reduces O (u 1) w ∧ w ≠ 0
  a : Common O θ (v 2) (u 2)
  t : Common O θ (v 14) (u 14)

noncomputable def dlP (u : ℕ → K) := u 14*pd.eval u
noncomputable def dlZ (u : ℕ → K) := 2*zd.eval u
noncomputable def dlY (u : ℕ → K) := 4*u 14*yd.eval u
noncomputable def dlA (u : ℕ → K) := 4*vd.eval u
noncomputable def dlI (u : ℕ → K) := u 0*u 4

theorem Profiles.factor (c : Profiles O θ v u) (co : ConstantsIn O)
    (n : ℕ) (m : ℕ) (l : ℕ) (hn : l≠0) :
    Common O θ ((l:K)*v 2^n*v 14^m) ((l:K)*u 2^n*u 14^m) := by
  exact ((Common.lit O θ co l hn).mul (c.a.pow n)).mul (c.t.pow m)

theorem Profiles.unitG (c : Profiles O θ v u) (co : ConstantsIn O) :
    Common O θ (outg.M.eval v) (outg.M.eval u) := by
  simpa only [outg,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,
    powHW1j_eval,Nat.cast_ofNat,mul_assoc] using c.factor co 4 3 16 (by decide)

theorem equationG (u : ℕ → K) :
    16*outg.N.eval u=funG (dlP u) (dlZ u) (dlY u) (dlA u) (dlI u) (u 14) (u 1) := by
  simp only [outg,dlP,dlZ,dlY,dlA,dlI,vd,pd,yd,zd,funG,mul_evalHW1j,add_evalHW1j,
    lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,Int.cast_neg,Int.cast_one,powHW1j_eval]
  ring

theorem Profiles.subG (c : Profiles O θ v u)
    (p : Matched O θ 1 (outg.N.eval v) (outg.N.eval u)) :
    Tiny134 O θ (funG (dlP v-dlP u) (dlZ v-dlZ u) (dlY v-dlY u)
      (dlA v-dlA u) (dlI u) (u 14) (u 1)) := by
  have h := p.diff.num 16
  have hi : dlI v=dlI u := by rw [dlI,dlI,c.e0,c.e4]
  rw [mul_one,Int.cast_ofNat,mul_sub,equationG,equationG,hi,c.et,c.e1] at h
  convert h using 1
  unfold funG
  ring

theorem Profiles.unitB (c : Profiles O θ v u) (co : ConstantsIn O) :
    Common O θ (outb.M.eval v) (outb.M.eval u) := by
  simpa only [outb,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,
    powHW1j_eval,Nat.cast_ofNat,mul_assoc] using c.factor co 6 5 64 (by decide)

theorem equationB (u : ℕ → K) :
    16*outb.N.eval u=funB (dlP u) (dlZ u) (dlY u) (dlA u) (dlI u) (u 14) (u 1) := by
  simp only [outb,dlP,dlZ,dlY,dlA,dlI,vd,pd,yd,zd,funB,mul_evalHW1j,add_evalHW1j,
    lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,Int.cast_neg,Int.cast_one,powHW1j_eval]
  ring

theorem Profiles.subB (c : Profiles O θ v u)
    (p : Matched O θ 1 (outb.N.eval v) (outb.N.eval u)) :
    Tiny134 O θ (funB (dlP v-dlP u) (dlZ v-dlZ u) (dlY v-dlY u)
      (dlA v-dlA u) (dlI u) (u 14) (u 1)) := by
  have h := p.diff.num 16
  have hi : dlI v=dlI u := by rw [dlI,dlI,c.e0,c.e4]
  rw [mul_one,Int.cast_ofNat,mul_sub,equationB,equationB,hi,c.et,c.e1] at h
  convert h using 1
  unfold funB
  ring

theorem Profiles.unitC (c : Profiles O θ v u) (co : ConstantsIn O) :
    Common O θ (outc.M.eval v) (outc.M.eval u) := by
  simpa only [outc,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,
    powHW1j_eval,Nat.cast_ofNat,mul_assoc] using c.factor co 8 7 256 (by decide)

theorem equationC (u : ℕ → K) :
    16*outc.N.eval u=funC (dlP u) (dlZ u) (dlY u) (dlA u) (dlI u) (u 14) (u 1) := by
  simp only [outc,dlP,dlZ,dlY,dlA,dlI,vd,pd,yd,zd,funC,mul_evalHW1j,add_evalHW1j,
    lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,Int.cast_neg,Int.cast_one,powHW1j_eval]
  ring

theorem Profiles.subC (c : Profiles O θ v u)
    (p : Matched O θ 1 (outc.N.eval v) (outc.N.eval u)) :
    Tiny134 O θ (funC (dlP v-dlP u) (dlZ v-dlZ u) (dlY v-dlY u)
      (dlA v-dlA u) (dlI u) (u 14) (u 1)) := by
  have h := p.diff.num 16
  have hi : dlI v=dlI u := by rw [dlI,dlI,c.e0,c.e4]
  rw [mul_one,Int.cast_ofNat,mul_sub,equationC,equationC,hi,c.et,c.e1] at h
  convert h using 1
  unfold funC
  ring

theorem Profiles.unitF (c : Profiles O θ v u) (co : ConstantsIn O) :
    Common O θ (outf.M.eval v) (outf.M.eval u) := by
  simpa only [outf,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,
    powHW1j_eval,Nat.cast_ofNat,mul_assoc] using c.factor co 9 8 512 (by decide)

theorem equationF (u : ℕ → K) :
    16*outf.N.eval u=funF (dlP u) (dlZ u) (dlY u) (dlA u) (dlI u) (u 14) (u 1) := by
  simp only [outf,dlP,dlZ,dlY,dlA,dlI,vd,pd,yd,zd,funF,mul_evalHW1j,add_evalHW1j,
    lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat,Int.cast_neg,Int.cast_one,powHW1j_eval]
  ring

theorem Profiles.subF (c : Profiles O θ v u)
    (p : Matched O θ 1 (outf.N.eval v) (outf.N.eval u)) :
    Tiny134 O θ (funF (dlP v-dlP u) (dlZ v-dlZ u) (dlY v-dlY u)
      (dlA v-dlA u) (dlI u) (u 14) (u 1)) := by
  have h := p.diff.num 16
  have hi : dlI v=dlI u := by rw [dlI,dlI,c.e0,c.e4]
  rw [mul_one,Int.cast_ofNat,mul_sub,equationF,equationF,hi,c.et,c.e1] at h
  convert h using 1
  unfold funF
  ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
