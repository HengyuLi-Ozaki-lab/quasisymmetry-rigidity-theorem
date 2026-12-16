import DefsTT
import Atlas0ax
import Laws0bc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CommonTT
open PackT Series0ax Labels0au
open Taylor0av (sc eul)
variable {F : Type} [_root_.Field F] [CharZero F] {σ : ℕ→F}
variable {L w x t v : ℕ→F} {L₁ W₁ X₁ T₁ V₁ : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 180000000
set_option maxRecDepth 320000

noncomputable def clock (x : Vec) := conv (Series0ax.unit (.neg (.lit 2))) x
noncomputable def lift (x v : Vec) : ℕ→Vec :=
  @Nat.rec (fun _ => Vec) v (fun _ d => conv (clock x) (flux 0 d))
noncomputable def mesh (L w x t : Vec) (i : ℕ) : Vec :=
  if i=0 then Series0ax.time else if 2 ≤ i ∧ i ≤ 16 then Series0ax.unit (L i) else
  if i=41 then w else if 42 ≤ i ∧ i<52 then lift x x (i-42) else
  if 52 ≤ i ∧ i<62 then lift x t (i-52) else fun _ => Series0ax.Z
noncomputable def flow (L w x t : Vec) : Vec :=
  let a := Series0ax.unit (L 2)
  let l := Series0ax.unit (L 4)
  let s := Series0ax.time
  plus (minus (plus (plus (conv (clock x) (flux 0 w)) (pw w 2))
    (Series0ax.unit ((L 2).mul (L 3))))
    (conv (conv a (minus l (conv (Series0ax.atom 2) t))) s))
    (conv (pw a 2) (pw s 2))

theorem eul_ok (nz : basis σ ≠ 0) (a : Fit σ v V₁) : Fit σ (eul v) (flux 0 V₁) := by
  have d := a.flux nz 0
  have z : Taylor0av.prod (sc ((0:ℕ):F)) v=0 := by
    funext i
    rw [Series0ax.scalar,Nat.cast_zero,zero_mul];rfl
  rw [z,sub_zero] at d
  exact d

theorem clock_ok (nz : basis σ ≠ 0) (a : Fit σ x X₁) :
    Fit σ (Slow0bc.rate x) (clock X₁) := by
  have h := make (PackT.Correct.lit σ 2).neg
  simp only [Nat.cast_ofNat] at h
  exact h.conv a nz

theorem lift_ok (nz : basis σ ≠ 0) (a : Fit σ x X₁) (b : Fit σ v V₁) (i : ℕ) :
    Fit σ (Slow0bc.chain x v i) (lift X₁ V₁ i) := by
  induction i with
  | zero => exact b
  | succ _ ih => exact (clock_ok nz a).conv (eul_ok nz ih) nz

theorem mesh_ok (nz : basis σ ≠ 0)
    (c : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (L i) (L₁ i))
    (a : Fit σ w W₁) (b : Fit σ x X₁) (d : Fit σ t T₁) (i : ℕ) :
    Fit σ (Slow0bc.chart L w x t i) (mesh L₁ W₁ X₁ T₁ i) := by
  rw [Slow0bc.chart,mesh]
  split_ifs with p y
  · exact Fit.time _
  · exact make (c i y.1 y.2)
  · exact a
  · exact lift_ok nz b b _
  · exact lift_ok nz b d _
  · exact fun _ => lit_z _

theorem flow_ok (nz : basis σ ≠ 0)
    (c : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (L i) (L₁ i))
    (a : Fit σ w W₁) (b : Fit σ x X₁) (d : Fit σ t T₁) :
    Fit σ (Slow0bc.riccati L w x t) (flow L₁ W₁ X₁ T₁) := by
  have na := c 2 (by decide) (by decide)
  have nb := c 3 (by decide) (by decide)
  have l := make (c 4 (by decide) (by decide))
  have s := Fit.time σ
  have e := Fit.atom σ 2
  simp only [Nat.cast_ofNat] at e
  have x₁ := (((clock_ok nz b).conv (eul_ok nz a) nz).plus (a.pw nz 2) nz).plus
    (make (na.mul nb)) nz
  have x₂ := ((make na).conv (l.minus (e.conv d nz) nz) nz).conv s nz
  exact (x₁.minus x₂ nz).plus (((make na).pw nz 2).conv (s.pw nz 2) nz) nz

end QSR.Integration.Ord.AxisField.Lower.CommonTT
