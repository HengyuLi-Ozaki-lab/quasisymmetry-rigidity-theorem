import FaultGj
import TipsGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3700000000
set_option maxRecDepth 260000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGg.Taylor (Curve Params rigid seed tip dip)
open FastGj (guide force phase0 phase1 phase2 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 fault2 fault3 fault4 fault5)
variable {s : K} {p : Params}

theorem tipV (p : Params) (n d : ℕ) (e : Expr68) :
    (Curve.mk (.add (.mul (.lit n) (.atom 5)) (.mul (.atom 1) e)) d).start p=(n:ℂ)*p.N/d := by
  change ((n:ℂ)*p.N+0*e.read (seed p))/d=_
  rw [zero_mul,add_zero]

theorem force_eq (q : Params) (s : K) :
    force.atK q s=1+(70/3)*s+FastGe.c q.B*s^2 := by
  change (((3:ℕ):K)+s*(((70:ℕ):K)+((3:ℕ):K)*(FastGe.c q.B*s)))/((3:ℕ):K)=_
  simp only [Nat.cast_ofNat]
  ring

theorem start4 (p : Params) : FastGj.phase4.start p=1 := by
  unfold FastGj.phase4;rw [tip] <;> norm_num <;> ring

theorem start5 (p : Params) : FastGj.phase5.start p=1/2 := by
  unfold FastGj.phase5;rw [tip] <;> norm_num <;> ring

theorem start6 (p : Params) : FastGj.phase6.start p=0 := by
  unfold FastGj.phase6;rw [dip]

theorem start7 (p : Params) : FastGj.phase7.start p=0 := by
  unfold FastGj.phase7;rw [dip]

theorem start8 (p : Params) : FastGj.phase8.start p=0 := by
  unfold FastGj.phase8;rw [dip]

theorem start9 (p : Params) : FastGj.phase9.start p=0 := by
  unfold FastGj.phase9;rw [dip]

theorem start10 (p : Params) : FastGj.phase10.start p=p.N := by
  unfold FastGj.phase10;rw [tipV] <;> norm_num <;> ring

theorem start11 (p : Params) : FastGj.phase11.start p=0 := by
  unfold FastGj.phase11;rw [dip]

theorem start12 (p : Params) : FastGj.phase12.start p=0 := by
  unfold FastGj.phase12;rw [dip]

theorem start13 (p : Params) : FastGj.phase13.start p=0 := by
  unfold FastGj.phase13;rw [dip]

theorem start14 (p : Params) : FastGj.phase14.start p=0 := by
  unfold FastGj.phase14;rw [dip]
theorem fixed2 : rigid FastGj.fault2.body=true := by decide +kernel
theorem fixed3 : rigid FastGj.fault3.body=true := by decide +kernel
theorem fixed4 : rigid FastGj.fault4.body=true := by decide +kernel
theorem fixed5 : rigid FastGj.fault5.body=true := by decide +kernel
theorem nominal : rigid FastGj.phase3.body=true := by decide +kernel

theorem frozen_zero (e : Expr68) (r : rigid e=true) (p : Params)
    {n : ℕ} (z : (Curve.mk (.mul (.lit 1) e) n).start p=0) (nz : (n:ℂ)≠0) :
    e.read (TenJet.env p.B p.D p.N 1)=0 := by
  have t (v : Expr68) : rigid v=true →
      v.read (seed p)=v.read (TenJet.env p.B p.D p.N 1) := by
    induction v with
    | atom i =>
      change decide (i≠1)=true → seed p i=TenJet.env p.B p.D p.N 1 i
      intro h
      unfold seed TenJet.env
      rw [if_neg (of_decide_eq_true h),if_neg (of_decide_eq_true h)]
    | lit n => intro; rfl
    | neg e a => intro j;exact congrArg Neg.neg (a j)
    | add e f a b =>
      intro j
      obtain ⟨i,k⟩ := Bool.and_eq_true _ _ |>.mp (show (rigid e && rigid f)=true from j)
      exact congrArg₂ (·+·) (a i) (b k)
    | mul e f a b =>
      intro j
      obtain ⟨i,k⟩ := Bool.and_eq_true _ _ |>.mp (show (rigid e && rigid f)=true from j)
      exact congrArg₂ (·*·) (a i) (b k)
    | pow e m a => intro j;exact congrArg (fun x=>x^m) (a j)
  change ((1:ℕ):ℂ)*e.read (seed p)/(n:ℂ)=0 at z
  rw [Nat.cast_one,one_mul,t e r] at z
  exact (div_eq_zero_iff.mp z).resolve_right nz
end QSR.Integration.Ord.AxisField.Lower.FastGk
