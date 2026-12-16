import Assembly137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (r : Remaining) {σ : ℕ → K} {ρ : K}

theorem extended138 (mi : ∀ j, σ j ∈ intrinsic h) :
    ∀ j, extend133 h r σ j ∈ intrinsic h := by
  intro j
  unfold extend133
  split
  · exact mi _
  · have mc : ∀ c : ℝ, realInclusion c ∈ intrinsic h :=
      fun c => (intrinsic h).algebraMap_mem (c:ℂ)
    by_cases hj : j ≤ 33
    · interval_cases j
      · exact mc (r.m₂ 0)
      · exact mc (r.m₂ 1)
      · exact mc (r.m₂ 2)
      · exact mc (r.f₃ 0)
      · exact mc (r.f₃ 1)
      · exact mc (r.f₃ 2)
      · exact mc (r.f₃ 3)
      · exact mc r.n₂
    · have e : raw132 j = .lit 0 := by
        unfold raw132
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      unfold actual132
      rw [e]
      change ((0:ℕ):K) ∈ intrinsic h
      rw [Nat.cast_zero]
      exact zero_mem _

theorem drive138 (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ) :
    ∀ i : ℕ, i < 16 → ρ*δ (extend133 h r σ i) = (drive131 i).eval (extend133 h r σ) := by
  intro i hi
  rw [restrict133 h r σ (drive131 i) (by interval_cases i <;> decide +kernel)]
  have e : extend133 h r σ i = σ i := if_pos (by omega : i<26)
  rw [e]
  exact law i hi

theorem lift_rows138 (rows : FieldRows h r) (sq : σ 0^2 = -1)
    (ng : σ 1 ≠ 0) (na : σ 2 ≠ 0) (nA : σ 9 ≠ 0) (nd : σ 10 ≠ 0) (nz : σ 13 ≠ 0)
    (law : ∀ j, (L133 j).eval (extend133 h r σ) =
      t133.eval (extend133 h r σ)^hd133 j*actual132 h r j) :
    fullP133.eval (extend133 h r σ) = 0 ∧ fullH133.eval (extend133 h r σ) = 0 ∧
      fullG133.eval (extend133 h r σ) = 0 := by
  obtain ⟨p,m,n⟩ := vanish132 h r rows
  let ξ := extend133 h r σ
  have k := nzMultiplier133 (σ:=ξ) sq ng na nA nd nz
  have zp := lift133 h r (σ:=ξ) sq jetP132 scaleP133 fullP133 law p
    (k 2 3 0 3 false (by decide)) compareP133
  have zm := lift133 h r (σ:=ξ) sq jetH132 scaleH133 fullH133 law m
    (k 4 4 1 4 true (by decide)) compareH133
  have zn := lift133 h r (σ:=ξ) sq jetG132 scaleG133 fullG133 law n
    (k 2 5 1 6 false (by decide)) compareG133
  exact ⟨zp,zm,zn⟩

end QSR.Integration.Ord.AxisField.Lower
