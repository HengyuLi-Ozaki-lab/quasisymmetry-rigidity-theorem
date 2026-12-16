import CoreTQ
import Atlas0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTQ
open FaceZ





open Series0ax
open Taylor0av (sc prod power eul track)
variable {F : Type} [Field F] [CharZero F] {σ : ℕ→F}
variable {v u0 x t L : ℕ→F} {V0 U0 X0 T0 R0 : Vec}
set_option linter.unusedSectionVars false

noncomputable def vectorize (m : ℕ→Vec) : Expr68→Vec :=
  @Expr68.rec (fun _ => Vec) m Series0ax.atom (fun _ => Series0ax.neg)
    (fun _ _ => conv) (fun _ _ => Series0ax.plus) (fun _ n a => pw a n)

noncomputable def chart (L V U X T : Vec) (i : ℕ) : Vec :=
  if i=0 then Series0ax.time else if i=1 then U else if i≤16 then Series0ax.unit (L i) else
  if i=17 then Series0ax.atom 1 else if i≤23 then Series0ax.iterate V 1 X (i-18) else
    Series0ax.iterate V 1 T (min (i-24) 5)

noncomputable def projV (L v u t : Vec) : Vec :=
  let a := Series0ax.unit (L 2)
  let b := Series0ax.unit (L 3)
  let l := Series0ax.unit (L 4)
  let s := Series0ax.time
  Series0ax.minus (Series0ax.plus
    (conv (Series0ax.minus (Series0ax.minus v (Series0ax.atom 1))
      (conv (conv a b) (pw s 2))) (pw u 2))
    (conv (conv (conv a (Series0ax.minus (conv l s) (conv (Series0ax.atom 2) t))) (pw s 3)) u))
    (conv (pw a 2) (pw s 6))

noncomputable def projU (v u x : Vec) : Vec :=
  Series0ax.minus (conv v (Series0ax.flux 0 u))
    (conv (conv (Series0ax.atom 2) (Series0ax.plus v x)) u)

noncomputable def boxF (u : Vec) (d : PackT.Data) : Vec :=
  conv (conv (pw Series0ax.time 3) (pw u 2)) (Series0ax.unit d)

theorem vectorize_ok {m : ℕ→Vec} {α : ℕ→ℕ→F} (nz : basis σ≠0)
    (v : ∀ i, Fit σ (α i) (m i)) (e : Expr68) :
    Fit σ (image α e) (vectorize m e) := by
  induction e with
  | atom i => exact v i
  | lit n => exact Fit.atom _ n
  | neg _ a => exact a.neg
  | mul _ _ a b => exact a.conv b nz
  | add _ _ a b => exact a.plus b nz
  | pow _ n a => exact a.pw nz n

theorem chart_ok (nz : basis σ≠0)
    (c : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (L i) (R0 i))
    (hv : Fit σ v V0) (hu : Fit σ u0 U0) (hx : Fit σ x X0) (ht : Fit σ t T0)
    (i : ℕ) : Fit σ (table L v u0 x t i) (chart R0 V0 U0 X0 T0 i) := by
  rw [table,chart]
  split_ifs with a b d
  · exact Fit.time _
  · exact hu
  · exact make (c i (by omega) d)
  · simpa only [Nat.cast_one] using Fit.atom σ 1
  · exact hv.iterate hx nz _ _
  · exact hv.iterate ht nz _ _

theorem projV_ok (nz : basis σ≠0)
    (c : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (L i) (R0 i))
    (hv : Fit σ v V0) (hu : Fit σ u0 U0) (ht : Fit σ t T0) :
    Fit σ (flowV L v u0 t) (projV R0 V0 U0 T0) := by
  have one : Fit σ (sc 1) (Series0ax.atom 1) := by simpa only [Nat.cast_one] using Fit.atom σ 1
  have two : Fit σ (sc 2) (Series0ax.atom 2) := by simpa only [Nat.cast_ofNat] using Fit.atom σ 2
  have a := make (c 2 (by decide) (by decide))
  have b := make (c 3 (by decide) (by decide))
  have l := make (c 4 (by decide) (by decide))
  have s := Fit.time σ
  have q0 := ((hv.minus one nz).minus ((a.conv b nz).conv (s.pw nz 2) nz) nz).conv (hu.pw nz 2) nz
  have q1 := ((a.conv ((l.conv s nz).minus (two.conv ht nz) nz) nz).conv (s.pw nz 3) nz).conv hu nz
  have q2 := (a.pw nz 2).conv (s.pw nz 6) nz
  exact (q0.plus q1 nz).minus q2 nz

theorem projU_ok (nz : basis σ≠0) (hv : Fit σ v V0) (hu : Fit σ u0 U0) (hx : Fit σ x X0) :
    Fit σ (flowU v u0 x) (projU V0 U0 X0) := by
  have two : Fit σ (sc 2) (Series0ax.atom 2) := by simpa only [Nat.cast_ofNat] using Fit.atom σ 2
  have d := hu.flux nz 0
  have z : Taylor0av.prod (sc ((0:ℕ):F)) u0=0 := by
    funext i
    rw [Series0ax.scalar,Nat.cast_zero,zero_mul];rfl
  rw [z,sub_zero] at d
  exact (hv.conv d nz).minus ((two.conv (hv.plus hx nz) nz).conv hu nz) nz

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
