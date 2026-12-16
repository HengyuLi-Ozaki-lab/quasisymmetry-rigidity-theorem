import FactsTR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def updateR (d : Vec) (i : ℕ) (t : Term55) : Vec :=
  fun n => if n=i then run d t else d n

theorem amend (f : Facts σ) {k : ℕ} {t : Term55}
    (u : Input σ d0) (v : σ k=ev σ t) : Input σ (updateR d0 k t) := by
  intro n
  rw [updateR]
  split
  · next e =>
    subst n
    rw [v]
    exact run_correct (τ:=σ) f.nz u t
  · exact u n

noncomputable def linTest (d : Vec) (goal h k c p q : Term55) : Bool :=
  let lit := run PackT.Data.atom
  zeroCheck ((((lit goal).plus ((lit h).mul (run d p)).neg).plus
    ((lit k).mul (run d q)).neg).plus ((lit c).mul (lit quad)).neg)

theorem lin (f : Facts σ) (u : Input σ d0) {goal p q : Term55}
    (h k c : Term55) (hp : ev σ p=0) (hq : ev σ q=0)
    (ok : linTest d0 goal h k c p q=true) : ev σ goal=0 := by
  have src := run_correct (τ:=σ) f.nz (base σ)
  have lp := run_correct (τ:=σ) f.nz u p
  have lq := run_correct (τ:=σ) f.nz u q
  have e := (((src goal).plus ((src h).mul lp).neg).plus
    ((src k).mul lq).neg).plus ((src c).mul (src quad)).neg
  rw [hp,hq,f.cycle,mul_zero,mul_zero,mul_zero,neg_zero,add_zero,add_zero,add_zero] at e
  exact zero_spec e f.nz ok

theorem step (f : Facts σ) (u : Input σ d0) {i : ℕ} {s0 p q : Term55}
    (h k c : Term55) (hp : ev σ p=0) (hq : ev σ q=0)
    (ok : linTest d0 (.sub (.atom i) s0) h k c p q=true) : σ i=ev σ s0 :=
  sub_eq_zero.mp (lin f u h k c hp hq ok)

theorem splitStep (f : Facts σ) (u : Input σ d0) {p q v : Term55}
    (c : Term55) (hv : ev σ v=0)
    (rp : plain p=true) (rq : plain q=true)
    (ok : linTest d0 (.add p (.mul (.atom 15) q)) (.lit 1) (.lit 0) c v (.lit 0)=true) :
    ev σ p=0 ∧ ev σ q=0 :=
  f.split p q rp rq
    (lin f u (.lit 1) (.lit 0) c hv (show ev σ (.lit 0)=0 from rfl) ok)

noncomputable def tab0 (d : Vec) := d
theorem path0 (_f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab0 d) := u

theorem pad (σ : ℕ→F) : ev σ (.lit 0)=0 := rfl

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
