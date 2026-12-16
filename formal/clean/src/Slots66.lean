import Start66
import Chart66
import Point66

/-! Choose one nonzero direction for the infinite chart and evaluate
all the rescaled inputs at that direction. No relative size of ε and e
is assumed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

noncomputable def coords66 : Fin 10 → K :=
  ![4+(k h)^6*(c.V:K)^2,
    seed58 h c 3 (k h), seed58 h c 3 (j h),
    seed58 h c 4 (k h), seed58 h c 4 (j h),
    seed58 h c 5 (k h), seed58 h c 5 (j h),
    seed58 h c 6 (k h), seed58 h c 6 (j h), (c.e:K)]

include p in
theorem direction_point66 (rows : FieldRows h r) (e : residue O c.e = 0) (u1 : c.U = 1) :
    ∃ s y, Direction66 O (coords66 h c) s y := by
  obtain ⟨q2,zero⟩ := measured_point66 h r p c rows e u1
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using p.base.specialize (4:ℂ)
  have start := four.add ((p.curv.pow 6).mul ((Reduces.self c.V).pow 2))
  rw [one_pow,one_mul,q2,add_neg_cancel] at start
  have last : Reduces O (c.e:K) 0 := e ▸ Reduces.self c.e
  apply direction66
  · exact fun hz => c.ne (Subtype.ext hz)
  intro n
  fin_cases n
  · exact start
  · exact (zero 3 (by decide) (by decide)).1
  · exact (zero 3 (by decide) (by decide)).2
  · exact (zero 4 (by decide) (by decide)).1
  · exact (zero 4 (by decide) (by decide)).2
  · exact (zero 5 (by decide) (by decide)).1
  · exact (zero 5 (by decide) (by decide)).2
  · exact (zero 6 (by decide) (by decide)).1
  · exact (zero 6 (by decide) (by decide)).2
  · exact last

include p in
theorem scale_point66 (u1 : c.U = 1) (s : K) (y : Fin 10 → ResidueField O)
    (dir : Direction66 O (coords66 h c) s y) :
    ∃ ρ : ℕ → ResidueField O, Scaled66 O ((δ (k h))⁻¹) (c.e:K) s (symbol55 h r) ρ ∧
      ρ 0 = 1 ∧ ρ 1 = 0 ∧ ρ 2 = putConstant p.base (m.a:ℂ) ∧
      ρ 3 = putConstant p.base (m.b:ℂ) ∧ ρ 4 = putConstant p.base (m.lam:ℂ) ∧
      ρ 17 = 1 ∧ ρ 18 = 1 ∧ ρ 19 = y 1 ∧ ρ 20 = y 3 ∧ ρ 21 = y 5 ∧ ρ 22 = y 7 ∧
      ρ 23 = 0 ∧ ρ 24 = residue O c.V ∧ ρ 25 = y 2 ∧ ρ 26 = y 4 ∧ ρ 27 = y 6 ∧ ρ 28 = y 8 := by
  let ε := (δ (k h))⁻¹
  let val := fun (a : ℝ) => putConstant p.base (a:ℂ)
  let ρ : ℕ → ResidueField O := fun i => if hi : i < 34 then
    ![1,0,val m.a,val m.b,val m.lam,val r.K₀,val (r.p₂ 0),val (r.p₂ 1),val (r.p₂ 2),
      val (r.m₂ 0),val (r.m₂ 1),val (r.m₂ 2),val (r.f₃ 0),val (r.f₃ 1),val (r.f₃ 2),val (r.f₃ 3),
      val r.n₂,1,1,y 1,y 3,y 5,y 7,0,residue O c.V,y 2,y 4,y 6,y 8,
      val r.C₂,val (r.m₃ 0),val (r.m₃ 1),val (r.m₃ 2),val (r.m₃ 3)] ⟨i,hi⟩ else 0
  refine ⟨ρ,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have plain (x : K) (v : ResidueField O) (red : Reduces O x v) :
      Reduces O ((ε^0*(c.e:K)^0*x)/s^0) v := by
    simpa only [pow_zero,one_mul,div_one] using red
  have cf (a : ℝ) : Reduces O ((ε^0*(c.e:K)^0*(realInclusion a))/s^0) (val a) :=
    plain _ _ (p.base.specialize (a:ℂ))
  have k1 : Reduces O ((ε^1*(c.e:K)^0*δ (k h))/s^0) 1 := by
    unfold ε
    rw [pow_one,pow_zero,pow_zero,mul_one,div_one,inv_mul_cancel₀ p.nonzero]
    exact Reduces.one O
  have k2 : Reduces O ((ε^2*(c.e:K)^1*δ (δ (k h)))/s^0) 1 := by
    have f := c.first
    rw [u1] at f
    change (1:K) = (c.e:K) * (ε^2 * δ (δ (k h))) at f
    rw [pow_one,pow_zero,div_one,mul_comm (ε^2),mul_assoc,← f]
    exact Reduces.one O
  have j2 : Reduces O ((ε^2*(c.e:K)^1*δ (δ (j h)))/s^0) (residue O c.V) := by
    have f := c.second
    change (c.V:K) = (c.e:K) * (ε^2 * δ (δ (j h))) at f
    rw [pow_one,pow_zero,div_one,mul_comm (ε^2),mul_assoc,← f]
    exact Reduces.self c.V
  have high (n : Fin 10) : Reduces O (coords66 h c n / s^1) (y n) := by
    rw [pow_one]
    exact dir.2.2.1 n
  intro i hi cost
  interval_cases i
  · exact plain _ _ p.curv
  · exact plain _ _ p.shear
  · exact cf m.a
  · exact cf m.b
  · exact cf m.lam
  · exact cf r.K₀
  · exact cf (r.p₂ 0)
  · exact cf (r.p₂ 1)
  · exact cf (r.p₂ 2)
  · exact cf (r.m₂ 0)
  · exact cf (r.m₂ 1)
  · exact cf (r.m₂ 2)
  · exact cf (r.f₃ 0)
  · exact cf (r.f₃ 1)
  · exact cf (r.f₃ 2)
  · exact cf (r.f₃ 3)
  · exact cf r.n₂
  · exact k1
  · exact k2
  · exact high 1
  · exact high 3
  · exact high 5
  · exact high 7
  · exact plain _ _ p.rate
  · exact j2
  · exact high 2
  · exact high 4
  · exact high 6
  · exact high 8
  · exact cf r.C₂
  · exact cf (r.m₃ 0)
  · exact cf (r.m₃ 1)
  · exact cf (r.m₃ 2)
  · exact cf (r.m₃ 3)
  · exact False.elim (Nat.lt_irrefl 99 cost)
  · exact False.elim (Nat.lt_irrefl 99 cost)

end QSR.Integration.Ord.AxisField.Fast
