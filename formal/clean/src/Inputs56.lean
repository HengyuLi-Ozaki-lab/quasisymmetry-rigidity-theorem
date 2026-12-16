import Small56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p
theorem first_rates :
    Reduces O ((δ (k h))⁻¹ * δ (k h)) 1 ∧
    Reduces O (scaledJet h c.e d.w 2 (k h)) (residue O c.U) ∧
    Reduces O (scaledJet h c.e d.w 2 (j h)) (residue O c.V) ∧
    Reduces O (scaledJet h c.e d.w 3 (j h)) (residue O d.T) := by
  rw [inv_mul_cancel₀ p.nonzero]
  refine ⟨Reduces.one O, ⟨c.U,?_,rfl⟩, ⟨c.V,?_,rfl⟩, ⟨d.T,?_,rfl⟩⟩
  · rw [c.first]
    change (c.e:K)*(((δ (k h))⁻¹)^2*δ (δ (k h))) =
      ((δ (k h))⁻¹)^2*(c.e:K)^1*(d.w:K)^0*δ (δ (k h))
    ring
  · rw [c.second]
    change (c.e:K)*(((δ (k h))⁻¹)^2*δ (δ (j h))) =
      ((δ (k h))⁻¹)^2*(c.e:K)^1*(d.w:K)^0*δ (δ (j h))
    ring
  · rw [d.scaled]
    change (d.w:K)*((c.e:K)^2*(((δ (k h))⁻¹)^3*δ (δ (δ (j h))))) =
      ((δ (k h))⁻¹)^3*(c.e:K)^2*(d.w:K)^1*δ (δ (δ (j h)))
    ring

theorem first_sized {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I) :
    Sized56 O ((δ (k h))⁻¹) c.e d.w (symbol55 h r) 3 4 := by
  have base (i : ℕ) (lo : order56 3 i = 0) (g : symbol55 h r i ∈ O) :
      ((δ (k h))⁻¹)^order56 3 i * (c.e:K)^level56 3 i * (d.w:K)^extra56 3 i *
        symbol55 h r i ∈ O := by
    simp only [extra56,level56,lo,Nat.zero_sub,Nat.zero_div,pow_zero,one_mul]
    exact g
  obtain ⟨a,u,v,t⟩ := first_rates h p c d
  have dd : ((δ (k h))⁻¹)^1 * (c.e:K)^0 * (d.w:K)^0 * δ (k h) ∈ O := by
    simpa only [pow_one,pow_zero,mul_one] using as_member a
  have z (x : ℝ) : realInclusion x ∈ O := p.base (x:ℂ)
  intro i ii ci
  interval_cases i
  · exact base 0 rfl (as_member p.curv)
  · exact base 1 rfl (as_member p.shear)
  · exact base 2 rfl (z m.a)
  · exact base 3 rfl (z m.b)
  · exact base 4 rfl (z m.lam)
  · exact base 5 rfl (z r.K₀)
  · exact base 6 rfl (z (r.p₂ 0))
  · exact base 7 rfl (z (r.p₂ 1))
  · exact base 8 rfl (z (r.p₂ 2))
  · exact base 9 rfl (z (r.m₂ 0))
  · exact base 10 rfl (z (r.m₂ 1))
  · exact base 11 rfl (z (r.m₂ 2))
  · exact base 12 rfl (z (r.f₃ 0))
  · exact base 13 rfl (z (r.f₃ 1))
  · exact base 14 rfl (z (r.f₃ 2))
  · exact base 15 rfl (z (r.f₃ 3))
  · exact base 16 rfl (z r.n₂)
  · exact dd
  · exact as_member u
  · exact as_member hi
  · exact False.elim ((by decide : ¬order56 3 20 ≤ 4) ci)
  · exact False.elim ((by decide : ¬order56 3 21 ≤ 4) ci)
  · exact False.elim ((by decide : ¬order56 3 22 ≤ 4) ci)
  · exact base 23 rfl (as_member p.rate)
  · exact as_member v
  · exact as_member t
  · exact False.elim ((by decide : ¬order56 3 26 ≤ 4) ci)
  · exact False.elim ((by decide : ¬order56 3 27 ≤ 4) ci)
  · exact False.elim ((by decide : ¬order56 3 28 ≤ 4) ci)
  · exact base 29 rfl (z r.C₂)
  · exact base 30 rfl (z (r.m₃ 0))
  · exact base 31 rfl (z (r.m₃ 1))
  · exact base 32 rfl (z (r.m₃ 2))
  · exact base 33 rfl (z (r.m₃ 3))
  · exact False.elim ((by decide : ¬order56 3 34 ≤ 4) ci)
  · exact False.elim ((by decide : ¬order56 3 35 ≤ 4) ci)

theorem physical_small {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (x : Term55) (test : small56 3 4 2 1 (runCode x) = true) :
    Reduces O (((δ (k h))⁻¹)^5 * (c.e:K)^3 * (d.w:K) * read55 h r x) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant p.base (m.a:ℂ)) :=
    p.curv.mul (p.base.specialize (m.a:ℂ))
  have nz : 1*putConstant p.base (m.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have a := check_small p.base p.small (first_sized h r p c d hi) u nz (runCode_spec h r x) test
  convert (Reduces.self c.e).mul a using 1
  · ring
  · rw [mul_zero]

end QSR.Integration.Ord.AxisField.Fast
