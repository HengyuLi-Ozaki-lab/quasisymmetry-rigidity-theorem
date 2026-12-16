import Layer20aj
import Solve30aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0s EndW0r Time0t
variable {β : ℚ} {l : ℕ} {C T α : ResidueField O}

theorem Sample.three (g : Sample h O s i ι β) (r : Remaining) (rows : FieldRows h r)
    (van : m.lam=0 ∧ r.p₂ 1=0) :
    β=1/2 ∧ 4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam=0 ∧
      ∃ C, Level h O s i (s^3) ι β 3 C 1 3 ∧ 21*(ι*C)=label g.co m.a := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have good : s*P h i /s^3 ∈ O := by
    by_contra bad
    obtain ⟨α,u⟩ := g.high bad
    have t := u.table r (fun _ => van)
    have x := observeA3 r rows g.toRotation t g.ri
    have y := observeB3 r rows g.toRotation t g.ri
    unfold Level.data at x y
    rw [peakA3] at x
    rw [peakB3] at y
    exact high_test g.lo g.hi g.na g.ni x y
  obtain ⟨C,u⟩ := g.rest (by decide) good
  have t := u.table r (fun _ => van)
  have x := observeA3 r rows g.toRotation t g.ri
  have y := congrArg (ι*·) (observeB3 r rows g.toRotation t g.ri)
  have w := congrArg (ι*·) (observeC3 r rows g.toRotation t g.ri)
  change residualA3 (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
    (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
    (label g.co (r.p₂ 2)) 3 β C 1 ι)=0 at x
  rw [baseA3] at x
  change ι*residualB3 (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
    (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
    (label g.co (r.p₂ 2)) 3 β C 1 ι)=ι*0 at y
  rw [baseB3 _ _ _ _ _ _ _ _ _ _ g.sqi,mul_zero] at y
  change ι*residualC3 (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
    (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
    (label g.co (r.p₂ 2)) 3 β C 1 ι)=ι*0 at w
  rw [baseC3 _ _ _ _ _ _ _ _ _ _ g.sqi,mul_zero] at w
  obtain ⟨eq,z,hc⟩ := low_three g.lo g.hi g.na x y w
  refine ⟨eq,?_,C,by simpa only [Nat.cast_ofNat] using u,hc⟩
  have d : 2*(m.a:ℂ)*(r.p₂ 0:ℂ)-(m.b:ℂ)*(r.p₂ 2:ℂ)=0 := by
    apply (putConstant g.co).injective
    rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,map_zero]
    exact z
  have q : 2*m.a*r.p₂ 0-m.b*r.p₂ 2=0 := by exact_mod_cast d
  rw [van.1,mul_zero,sub_zero]
  have na := m.a_ne
  field_simp
  linear_combination 2*q

theorem reduced_exception {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) (ik : Reduces O (k h) 0)
    (bad : Z₀ h∉O) :
    m.lam=0 ∧ r.p₂ 1=0 ∧ 4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam=0 ∧
      ∃ s i ι C, Level h O s i (s^3) ι (1/2) 3 C 1 3 ∧ 21*(ι*C)=label co m.a := by
  obtain ⟨s,i,ι,β,g⟩ := sample_at_exception gen rank r rows co ik bad
  have v := g.two r rows
  obtain ⟨eq,z,C,t,hc⟩ := g.three r rows v
  subst β
  exact ⟨v.1,v.2,z,s,i,ι,C,t,hc⟩

theorem finite_regular {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) (ik : Reduces O (k h) 0) :
    Z₀ h∈O ∨ m.lam=0 ∧ r.p₂ 1=0 ∧ 4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam=0 := by
  by_cases good : Z₀ h∈O
  · exact Or.inl good
  obtain ⟨a,b,c,_⟩ := reduced_exception gen rank r rows co ik good
  exact Or.inr ⟨a,b,c⟩

end QSR.Integration.Ord.AxisField.Lower.Double0aj
