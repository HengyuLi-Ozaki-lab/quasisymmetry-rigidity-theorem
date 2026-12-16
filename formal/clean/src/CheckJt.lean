import RowsJt
import CutGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TenJet
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f


open FastGg
noncomputable def shift (i : ℕ) : Term55 :=
  if i=3 then .sub (.atom 4) (.mul (.lit 2) (.atom 3)) else .atom i

noncomputable def linear (m n p q : Expr68) := Expr68.add (.mul m p) (.mul n q)
noncomputable def test (y x : Term55) := zeroCheck (runCode (.sub y x))

theorem passed {B C t : ℂ} {y x : Term55} (cert : test y x=true) :
    FastGg.value (env B C t 1) y=FastGg.value (env B C t 1) x := by
  have nz : basis (env B C t 1)≠0 := by change (1:ℂ)*1≠0;exact mul_ne_zero one_ne_zero one_ne_zero
  exact sub_eq_zero.mp (zero_spec (value_spec _ nz (.sub y x)) nz cert)

theorem changed (B C t : ℂ) (p : Expr68) :
    FastGg.value (env B C t 1) (p.term shift)=p.read (env (C-2*B) C t 1) := by
  rw [value_term]
  congr 1
  funext i
  by_cases hi : i=3
  · subst i
    change C-((2:ℕ):ℂ)*B=C-2*B
    simp only [Nat.cast_ofNat]
  · change FastGg.value (env B C t 1) (shift i)=_
    rw [shift,if_neg hi]
    change env B C t 1 i=_
    simp only [env,if_neg hi]

theorem equal (B C t : ℂ) {m n p q r : Expr68}
    (a : p.read (env B C t 1)=0) (b : q.read (env B C t 1)=0)
    (cert : test ((linear m n p q).term Term55.atom) (r.term shift)=true) :
    r.read (env (C-2*B) C t 1)=0 := by
  rw [←changed,←passed cert,value_term]
  change m.read (env B C t 1)*p.read (env B C t 1)+n.read (env B C t 1)*q.read (env B C t 1)=0
  rw [a,b,mul_zero,mul_zero,add_zero]

theorem eliminate (B C t : ℂ) {m n p q r : Expr68} {u : ℕ} (nu : u≠0)
    (a : p.read (env B C t 1)=0) (b : q.read (env B C t 1)=0)
    (cert : test ((linear m n p q).term Term55.atom) (.mul (.lit u) (r.term Term55.atom))=true) :
    r.read (env B C t 1)=0 := by
  have z := passed (B:=B) (C:=C) (t:=t) cert
  rw [value_term] at z
  change m.read (env B C t 1)*p.read (env B C t 1)+n.read (env B C t 1)*q.read (env B C t 1)=
    (u:ℂ)*FastGg.value (env B C t 1) (r.term Term55.atom) at z
  rw [value_term,a,b,mul_zero,mul_zero,add_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (Nat.cast_ne_zero.mpr nu)

theorem endgame (B C t : ℂ) {m n p q : Expr68} {u : ℕ} (nu : u≠0)
    (a : p.read (env B C t 1)=0) (b : q.read (env B C t 1)=0)
    (cert : test ((linear m n p q).term Term55.atom) (.lit u)=true) : False := by
  have z := passed (B:=B) (C:=C) (t:=t) cert
  rw [value_term] at z
  change m.read (env B C t 1)*p.read (env B C t 1)+n.read (env B C t 1)*q.read (env B C t 1)=(u:ℂ) at z
  rw [a,b,mul_zero,mul_zero,add_zero] at z
  exact (Nat.cast_ne_zero.mpr nu) z.symm

end QSR.Integration.Ord.AxisField.Lower.TenJet
