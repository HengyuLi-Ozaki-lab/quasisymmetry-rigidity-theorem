import DefsTi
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

structure Flat (p : Reader h O s α D q ν b g) (x : K) : Prop where
  reg : x∈O
  top : ∃ a : ℂ, Reduces O ((x-c a)*s/α) 0

theorem flat_c (p : Reader h O s α D q ν b g) (a : ℂ) : p.Flat (c a) := by
  refine ⟨p.clock.co a,a,?_⟩
  rw [sub_self,zero_mul,zero_div]
  exact Reduces.zero O

theorem flat_nat (p : Reader h O s α D q ν b g) (n : ℕ) : p.Flat n := by
  simpa only [c,map_natCast] using p.flat_c (n:ℂ)
theorem flat_int (p : Reader h O s α D q ν b g) (n : ℤ) : p.Flat n := by
  simpa only [c,map_intCast] using p.flat_c (n:ℂ)
theorem flat_zero (p : Reader h O s α D q ν b g) : p.Flat 0 := by
  simpa only [Nat.cast_zero] using p.flat_nat 0
theorem flat_one (p : Reader h O s α D q ν b g) : p.Flat 1 := by
  simpa only [Nat.cast_one] using p.flat_nat 1

theorem flat_s (p : Reader h O s α D q ν b g) : p.Flat s := by
  refine ⟨as_member p.clock.ts,0,?_⟩
  rw [show c 0=0 from map_zero _,sub_zero,←sq]
  exact p.small

theorem Flat.add (e : p.Flat x) (f : p.Flat y) : p.Flat (x+y) := by
  obtain ⟨a,r⟩ := e.top
  obtain ⟨b,t⟩ := f.top
  refine ⟨O.toSubring.add_mem e.reg f.reg,a+b,?_⟩
  convert saddW1f r t using 1
  simp only [c,map_add]
  ring

theorem Flat.mul (e : p.Flat x) (f : p.Flat y) : p.Flat (x*y) := by
  obtain ⟨a,r⟩ := e.top
  obtain ⟨z,t⟩ := f.top
  refine ⟨O.toSubring.mul_mem e.reg f.reg,a*z,?_⟩
  convert saddW1f (smulW1f r f.reg) (smulW1f t (p.clock.co a)) using 1
  simp only [c,map_mul]
  ring

theorem Flat.neg (e : p.Flat x) : p.Flat (-x) := by
  simpa only [c,map_neg,map_one,neg_one_mul] using (p.flat_c (-1)).mul e

theorem Flat.pow (e : p.Flat x) (n : ℕ) : p.Flat (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact p.flat_one
  | succ n ih => rw [pow_succ];exact ih.mul e

theorem Flat.euler (e : p.Flat x) (mx : x∈intrinsic h) : p.Flat (s*D x) := by
  obtain ⟨a,r⟩ := e.top
  refine ⟨as_member (p.clock.still _ mx e.reg),0,?_⟩
  rw [show c 0=0 from map_zero _,sub_zero]
  have m : x-c a∈intrinsic h := sub_mem mx ((intrinsic h).algebraMap_mem _)
  have f := smulW1f r (p.clock.log _ m)
  have dx : D (x-c a)=D x := by unfold c;rw [map_sub,Derivation.map_algebraMap,sub_zero]
  rw [dx] at f
  by_cases a0 : x=c a
  · rw [a0] at dx ⊢
    rw [sub_self,map_zero] at dx
    rw [←dx,mul_zero,zero_mul,zero_div]
    exact Reduces.zero O
  convert f using 1
  have ne := sub_ne_zero.mpr a0
  field_simp [p.na]
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
