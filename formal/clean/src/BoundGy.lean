import FlatGy
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}
open PackT SmallAB
variable {σ : ℕ → K}

structure Bounds (p : Reader h O s α D q ν b g) (σ : ℕ → K) : Prop where
  inv : p.Flat ((s*basis σ)⁻¹)
  nz : s*basis σ≠0
  coord : ∀ i : ℕ, i<62 → p.Flat (s^weight 1 i * σ i)

theorem Bounds.mono (v : p.Bounds σ) (n : ℕ) :
    p.Flat (s^count 1 n 62 * PackT.value σ n) := by
  have f (j : ℕ) (hj : j ≤ 62) :
      p.Flat (s ^ count 1 n j * (∏ i ∈ Finset.range j, σ i ^ digit n i)) := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change p.Flat (s ^ (0:ℕ) * 1)
      rw [pow_zero,one_mul]
      exact p.flat_one
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change p.Flat (s ^ (count 1 n j + weight 1 j * digit n j) * _)
      have z := (v.coord j hj).pow (digit n j)
      rw [mul_pow,←pow_mul] at z
      rw [pow_add]
      convert (ih (Nat.le_of_succ_le hj)).mul z using 1
      ring
  exact f 62 le_rfl

theorem Bounds.raw (v : p.Bounds σ) (a d : ℕ) (r : Raw)
    (u : SmallAB.allSmall 1 (a+1) d r=true) : p.Flat (s^a*r.meaning σ) := by
  induction r with
  | nil =>
    change p.Flat (s^a*0)
    rw [mul_zero]
    exact p.flat_zero
  | node n v₀ r ih =>
    change (SmallAB.under 1 (a+1) d n && SmallAB.allSmall 1 (a+1) d r) = true at u
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    refine Flat.add ?_ (ih t)
    unfold SmallAB.under at l
    simp only [decide_eq_true_eq] at l
    have ha : count 1 n 62 ≤ a := Nat.lt_succ_iff.mp l.1
    have u₀ := ((p.flat_s.pow (a-count 1 n 62)).mul (p.flat_int v₀)).mul (v.mono n)
    convert u₀ using 1
    calc
      _ = (s^(a-count 1 n 62)*s^count 1 n 62)*((v₀:K)*PackT.value σ n) := by
          rw [←pow_add,Nat.sub_add_cancel ha]
      _ = _ := by ring

theorem Bounds.transfer (f : p.Bounds σ) {v : PackT.Data} {a d : ℕ} {z : K}
    (val : PackT.Correct σ z v) (u : SmallAB.test 1 (a+1) d v=true) : p.Flat (s^a*z) := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (v.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : p.Flat ((v.s:K)⁻¹) := by
    simpa only [c,map_inv₀,map_natCast] using p.flat_c ((v.s:ℂ)⁻¹)
  rw [show a+1+v.d=a+v.d+1 by omega] at all
  have g₀ := f.raw (a+v.d) (d+v.d) v.p all
  rw [eq] at g₀
  have t := g₀.mul ((f.inv.pow v.d).mul inv)
  convert t using 1
  rw [pow_add,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ f.nz))).mpr
  rw [mul_pow]
  ring

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
