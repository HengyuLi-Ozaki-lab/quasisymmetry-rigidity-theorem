import FactsTT
import TerminalUa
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
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def update (d : Vec) (i : ℕ) (t : Term55) : Vec :=
  fun n => if n=i then run PackT.Data.atom t else d n

theorem amend (f : Facts σ) {k : ℕ} {t : Term55}
    (u : Input σ d0) (v : σ k=ev σ t) : Input σ (update d0 k t) := by
  intro n
  rw [update]
  split
  · next e =>
    subst n
    rw [v]
    exact run_correct (τ:=σ) f.nz (base σ) t
  · exact u n

noncomputable def testT (d : Vec) (goal c p : Term55) : Bool :=
  let lit := run PackT.Data.atom
  zeroCheck ((lit goal).plus ((lit c).mul (run d p)).neg)

theorem lin (f : Facts σ) (u : Input σ d0) {goal p : Term55}
    (c : Term55) (hp : ev σ p=0)
    (ok : testT d0 goal c p=true) : ev σ goal=0 := by
  have src := run_correct (τ:=σ) f.nz (base σ)
  have lp := run_correct (τ:=σ) f.nz u p
  have e := (src goal).plus ((src c).mul lp).neg
  rw [hp,mul_zero,neg_zero,add_zero] at e
  exact zero_spec e f.nz ok

theorem step (f : Facts σ) (u : Input σ d0) {i : ℕ} {s0 p : Term55}
    (c : Term55) (hp : ev σ p=0)
    (ok : testT d0 (.sub (.atom i) s0) c p=true) : σ i=ev σ s0 :=
  sub_eq_zero.mp (lin f u c hp ok)

structure Marks0 (σ : ℕ→F) : Prop where
  readX : σ 1=SlowUa.X0
  readL : σ 4=SlowUa.L0
  readD : σ 5=SlowUa.D0 (σ 3) (σ 24)
  readM : σ 6=SlowUa.M0 (σ 24)
  readN : σ 7=SlowUa.N0 (σ 3) (σ 24)

noncomputable def initX0 : Term55 := (.div (.lit 52) (.lit 9))
theorem fixX0 (g : Marks0 σ) : σ 1=ev σ initX0 := by
  change σ 1=(((52:ℕ):F)/((9:ℕ):F))
  rw [g.readX]
  simp only [SlowUa.X0,Nat.cast_ofNat]

noncomputable def initL0 : Term55 := (.div (.neg (.lit 80)) (.lit 27))
theorem fixL0 (g : Marks0 σ) : σ 4=ev σ initL0 := by
  change σ 4=((-((80:ℕ):F))/((27:ℕ):F))
  rw [g.readL]
  simp only [SlowUa.L0,Nat.cast_ofNat]

noncomputable def initD0 : Term55 := (.add (.sub (.div (.atom 3) (.lit 8)) (.div (.mul (.lit 28) (.atom 24)) (.lit 9))) (.div (.lit 202) (.lit 81)))
theorem fixD0 (g : Marks0 σ) : σ 5=ev σ initD0 := by
  change σ 5=((((σ 3)/((8:ℕ):F))-((((28:ℕ):F)*(σ 24))/((9:ℕ):F)))+(((202:ℕ):F)/((81:ℕ):F)))
  rw [g.readD]
  simp only [SlowUa.D0,Nat.cast_ofNat]

noncomputable def initM0 : Term55 := (.sub (.div (.mul (.lit 262) (.pow (.atom 24) 2)) (.lit 3069)) (.div (.mul (.lit 640) (.atom 24)) (.lit 2673)))
theorem fixM0 (g : Marks0 σ) : σ 6=ev σ initM0 := by
  change σ 6=(((((262:ℕ):F)*((σ 24)^2))/((3069:ℕ):F))-((((640:ℕ):F)*(σ 24))/((2673:ℕ):F)))
  rw [g.readM]
  simp only [SlowUa.M0,Nat.cast_ofNat]

noncomputable def initN0 : Term55 := (.sub (.sub (.sub (.sub (.mul (.mul (.neg (.lit 2)) (.atom 3)) (.atom 24)) (.div (.mul (.lit 200) (.atom 3)) (.lit 27))) (.div (.mul (.lit 846767) (.pow (.atom 24) 2)) (.lit 55242))) (.div (.mul (.lit 679040) (.atom 24)) (.lit 24057))) (.div (.lit 54400) (.lit 2187)))
theorem fixN0 (g : Marks0 σ) : σ 7=ev σ initN0 := by
  change σ 7=(((((((-((2:ℕ):F))*(σ 3))*(σ 24))-((((200:ℕ):F)*(σ 3))/((27:ℕ):F)))-((((846767:ℕ):F)*((σ 24)^2))/((55242:ℕ):F)))-((((679040:ℕ):F)*(σ 24))/((24057:ℕ):F)))-(((54400:ℕ):F)/((2187:ℕ):F)))
  rw [g.readN]
  simp only [SlowUa.N0,Nat.cast_ofNat]

noncomputable def tab0_0 : Vec := (update (update (update (update (update PackT.Data.atom 1 initX0) 4 initL0) 5 initD0) 6 initM0) 7 initN0)
theorem path0_0 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_0 := (amend f (amend f (amend f (amend f (amend f (base σ) (fixX0 g)) (fixL0 g)) (fixD0 g)) (fixM0 g)) (fixN0 g))

structure Marks1 (σ : ℕ→F) : Prop where
  readX : σ 1=SlowUa.X1
  readL : σ 4=SlowUa.L1
  readD : σ 5=SlowUa.D1 (σ 3) (σ 24)
  readM : σ 6=SlowUa.M1 (σ 24)
  readN : σ 7=SlowUa.N1 (σ 3) (σ 24)

noncomputable def initX1 : Term55 := (.div (.neg (.lit 7796)) (.lit 583))
theorem fixX1 (g : Marks1 σ) : σ 1=ev σ initX1 := by
  change σ 1=((-((7796:ℕ):F))/((583:ℕ):F))
  rw [g.readX]
  simp only [SlowUa.X1,Nat.cast_ofNat]

noncomputable def initL1 : Term55 := (.div (.neg (.lit 16761040)) (.lit 339889))
theorem fixL1 (g : Marks1 σ) : σ 4=ev σ initL1 := by
  change σ 4=((-((16761040:ℕ):F))/((339889:ℕ):F))
  rw [g.readL]
  simp only [SlowUa.L1,Nat.cast_ofNat]

noncomputable def initD1 : Term55 := (.sub (.sub (.div (.atom 3) (.lit 8)) (.div (.mul (.lit 8652) (.atom 24)) (.lit 583))) (.div (.lit 97380825566) (.lit 198155287)))
theorem fixD1 (g : Marks1 σ) : σ 5=ev σ initD1 := by
  change σ 5=((((σ 3)/((8:ℕ):F))-((((8652:ℕ):F)*(σ 24))/((583:ℕ):F)))-(((97380825566:ℕ):F)/((198155287:ℕ):F)))
  rw [g.readD]
  simp only [SlowUa.D1,Nat.cast_ofNat]

noncomputable def initM1 : Term55 := (.sub (.div (.mul (.neg (.lit 16572695)) (.pow (.atom 24) 2)) (.lit 56324338)) (.div (.mul (.lit 187925702337200) (.atom 24)) (.lit 28716034377723)))
theorem fixM1 (g : Marks1 σ) : σ 6=ev σ initM1 := by
  change σ 6=((((-((16572695:ℕ):F))*((σ 24)^2))/((56324338:ℕ):F))-((((187925702337200:ℕ):F)*(σ 24))/((28716034377723:ℕ):F)))
  rw [g.readM]
  simp only [SlowUa.M1,Nat.cast_ofNat]

noncomputable def initN1 : Term55 := (.sub (.sub (.sub (.sub (.mul (.mul (.neg (.lit 2)) (.atom 3)) (.atom 24)) (.div (.mul (.lit 41902600) (.atom 3)) (.lit 339889))) (.div (.mul (.lit 44844778177567) (.pow (.atom 24) 2)) (.lit 131348356216))) (.div (.mul (.lit 157647792499834197580) (.atom 24)) (.lit 16741448042212509))) (.div (.lit 3757331211435459200) (.lit 67350802343143)))
theorem fixN1 (g : Marks1 σ) : σ 7=ev σ initN1 := by
  change σ 7=(((((((-((2:ℕ):F))*(σ 3))*(σ 24))-((((41902600:ℕ):F)*(σ 3))/((339889:ℕ):F)))-((((44844778177567:ℕ):F)*((σ 24)^2))/((131348356216:ℕ):F)))-((((157647792499834197580:ℕ):F)*(σ 24))/((16741448042212509:ℕ):F)))-(((3757331211435459200:ℕ):F)/((67350802343143:ℕ):F)))
  rw [g.readN]
  simp only [SlowUa.N1,Nat.cast_ofNat]

noncomputable def tab1_0 : Vec := (update (update (update (update (update PackT.Data.atom 1 initX1) 4 initL1) 5 initD1) 6 initM1) 7 initN1)
theorem path1_0 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_0 := (amend f (amend f (amend f (amend f (amend f (base σ) (fixX1 g)) (fixL1 g)) (fixD1 g)) (fixM1 g)) (fixN1 g))

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
