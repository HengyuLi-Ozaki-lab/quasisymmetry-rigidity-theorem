import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

noncomputable def cat (p q : Raw) : Raw :=
  @Raw.rec (fun _ => Raw) q (fun n z _ r => Raw.node n z r) p

theorem cat_sum (ρ : ℕ → K) (e t a : K) (m d : ℕ) (r s : Raw) :
    Scale2s.sum ρ e t a m d (cat r s) =
      Scale2s.sum ρ e t a m d r + Scale2s.sum ρ e t a m d s := by
  induction r with
  | nil => exact (zero_add _).symm
  | node n c r ih =>
    change (c:K)*_ + Scale2s.sum ρ e t a m d (cat r s) =
      ((c:K)*Scale2s.block ρ e t a m d n + Scale2s.sum ρ e t a m d r) + _
    rw [ih,add_assoc]

def Part (r : Raw) (p : Data) : Prop := ∀ {O : ValuationSubring K} {ν : ℕ → K},
  Env2v O ν → Mod O (table ν)
    (Scale2s.sum (jet2v ν) (ν 0) (ν 2) (ν 11*ν 3) 9 3 r) p

theorem Part.join {r s : Raw} (a : Part r p) (b : Part s q) :
    Part (cat r s) (p.plus q) := by
  intro O ν v
  rw [cat_sum]
  exact (a v).plus (b v)

theorem part {r : Raw} (h : matchesU (squash (row jets 9 3 r)) p = true) :
    Part r p := by
  intro O ν v
  rw [← matchesU_spec _ _ h]
  have a (i : ℕ) : Correct (table ν) (jet2v ν i) (jets i) := by
    rw [←evalJ]
    exact pval_spec _ (env v).nz _
  exact (row_spec (env v) a 9 3 r).squash (env v)

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

