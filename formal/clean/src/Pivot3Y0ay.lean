import BandB0ax
import BandR0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]


noncomputable def simple (d : Vec) (i : ℕ) (t : Term55) : Vec :=
  fun n => if n=i then run PackT.Data.atom t else d n

theorem basisStep [CharZero E] {σ : ℕ→E} {d : Vec} {i : ℕ} {t : Term55}
    (f : Fact σ) (h : Under σ d) (e : σ i=ev σ t) : Under σ (simple d i t) := by
  intro n
  rw [simple]
  split
  · next z =>
    subst n
    rw [e]
    exact run_correct (τ:=σ) f.nz (base σ) t
  · exact h n

noncomputable def tab0 : Vec := PackT.Data.atom
theorem path0 [CharZero E] {σ : ℕ→E} (_f : Fact σ) : Under σ tab0 := base _

noncomputable def sol0 : Term55 := (.pow (.atom 0) 2)
theorem cert0 : Series0ax.lift tab0 rawB0
    (pair 16 0 0 31 false sol0)=true := by decide +kernel
theorem obtain0 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 31=ev σ sol0 :=
  pivot f (path0 f) (eqB0 f) cert0 (by decide)

noncomputable def tab1 : Vec := Series0ax.simple tab0 31 sol0
theorem path1 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab1 :=
  basisStep f (path0 f) (obtain0 f)

noncomputable def sol1 : Term55 := (.mul (.neg (.lit 1)) (.pow (.atom 0) 3))
theorem cert1 : Series0ax.lift tab1 rawB1
    (pair 32 0 0 32 false sol1)=true := by decide +kernel
theorem obtain1 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 32=ev σ sol1 :=
  pivot f (path1 f) (eqB1 f) cert1 (by decide)

noncomputable def tab2 : Vec := Series0ax.simple tab1 32 sol1
theorem path2 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab2 :=
  basisStep f (path1 f) (obtain1 f)

noncomputable def sol2 : Term55 := (.div (.add (.add (.mul (.neg (.lit 1)) (.mul (.atom 2) (.atom 3))) (.mul (.lit 2) (.mul (.atom 2) (.atom 13)))) (.add (.mul (.lit 4) (.pow (.atom 0) 4)) (.mul (.lit 6) (.mul (.pow (.atom 0) 2) (.atom 1))))) (.lit 12))
theorem cert2 : Series0ax.lift tab2 rawB2
    (pair 48 0 0 33 false sol2)=true := by decide +kernel
theorem obtain2 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 33=ev σ sol2 :=
  pivot f (path2 f) (eqB2 f) cert2 (by decide)

noncomputable def tab3 : Vec := Series0ax.simple tab2 33 sol2
theorem path3 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab3 :=
  basisStep f (path2 f) (obtain2 f)

noncomputable def sol3 : Term55 := (.div (.add (.add (.mul (.neg (.lit 3)) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.neg (.lit 1)) (.atom 0)) (.mul (.atom 3) (.atom 13)))) (.add (.mul (.atom 0) (.pow (.atom 13) 2)) (.add (.mul (.lit 12) (.pow (.atom 0) 3)) (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 3) (.atom 5)))))) (.lit 4))
theorem cert3 : Series0ax.lift tab3 rawR3
    (pair 512 1 0 16 false sol3)=true := by decide +kernel
theorem obtain3 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 16=ev σ sol3 :=
  pivot f (path3 f) (eqR3 f) cert3 (by decide)

noncomputable def tab4 : Vec := Series0ax.simple tab3 16 sol3
theorem path4 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab4 :=
  basisStep f (path3 f) (obtain3 f)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
