import Residue0ai
import Adjust0ai
import Wide0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t
variable {y : ResidueField O}

theorem slow_regular {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (g : Flow h O 0 y) : Z₀ h∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨i,ι,rot,ri,eq⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
  refine rot.regular g.co (as_member g.my) ?_ (as_member ri)
  by_contra out
  have sx : Reduces O (k h^2*X h) 0 := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
    have z := g.df.div two (by norm_num)
    rw [zero_div,show δ (k h^2)=2*X h*k h^2 from du h] at z
    convert z using 1
    ring
  have sy := FlowTag g ri
  rw [eq] at sy
  obtain ⟨e,J,d,v,j,sat⟩ := first_frame gen rank g.co g.hk rot ri sx sy out
  have nj : J≠0 := by
    rcases sat with s|s
    · exact j.moving gen rank s
    have val := j.rz
    rw [s] at val
    have t : v=1 := neg_injective (val.unique (Reduces.one O).neg)
    rcases j.first r rows with bad|good
    · exact (one_ne_zero (α:=ResidueField O) (t.symm.trans bad)).elim
    rw [←good,t]
    exact one_ne_zero
  obtain ⟨t,b⟩ := j.adjust nj
  rcases b.first r rows with slow|fast
  · have u : Locus h O t i ι 0 1 (d/J) 0 := slow ▸ b
    apply out
    exact u.quiet gen rank r rows (.inr rfl) (by
      rw [neg_zero,zero_add]
      exact mul_ne_zero (mul_ne_zero two_ne_zero u.na) u.ni)
  have u : Locus h O t i ι 0 1 (d/J) 1 := fast ▸ b
  exact u.fast r rows (.inr rfl) (by
    rw [zero_add]
    exact mul_ne_zero (mul_ne_zero two_ne_zero u.na) u.ni)

theorem finite_zero {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) (ik : Reduces O (k h) 0) :
    Z₀ h∈O ∨ ∃ f y, Flow h O f y ∧ f≠0 ∧
      f^2= -4*putConstant co (m.a:ℂ)^2 ∧ y=f/2 := by
  obtain ⟨f,y,g,_⟩ := incoming gen rank r rows co ik
  by_cases z : f=0
  · subst f
    exact Or.inl (slow_regular gen rank r rows g)
  rcases unit_regular gen rank r rows g z with reg|joint
  · exact Or.inl reg
  exact Or.inr ⟨f,y,g,z,joint⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
