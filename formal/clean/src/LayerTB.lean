import FinalTA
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
namespace CommonTB
open FaceZ





variable {t ρ x c d y f g : K} {v k w z : ResidueField O}

structure Scale (O : ValuationSubring K) (t ρ : K) : Prop where
  nz : ρ≠0
  st : Reduces O t 0
  sr : Reduces O ρ 0
  mt : t^2/ρ∈O

structure Layer (O : ValuationSubring K) (t ρ x c d : K) (v k : ResidueField O) : Prop where
  at0 : Reduces O c v
  small : Reduces O d 0
  rate : Reduces O ((x-c-t*d)/ρ) k

theorem Layer.ofBase (a : Reduces O x v) :
    Layer O t ρ x x 0 v 0 := by
  refine ⟨a,Reduces.zero O,?_⟩
  rw [sub_self,mul_zero,sub_zero,zero_div]
  exact Reduces.zero O

theorem Layer.num (O : ValuationSubring K) (t ρ : K) (n : ℕ) :
    Layer O t ρ n n 0 n 0 := Layer.ofBase (EqualAD.numV O n)

theorem Layer.value (u : Layer O t ρ x c d v k) (b : Scale O t ρ) :
    Reduces O x v := by
  have eq := (u.at0.add (b.st.mul u.small)).add (b.sr.mul u.rate)
  rw [mul_div_cancel₀ _ b.nz,zero_mul,zero_mul,add_zero,add_zero] at eq
  convert eq using 1
  ring

theorem Layer.neg (u : Layer O t ρ x c d v k) :
    Layer O t ρ (-x) (-c) (-d) (-v) (-k) := by
  refine ⟨u.at0.neg,by simpa only [neg_zero] using u.small.neg,?_⟩
  convert u.rate.neg using 1
  ring

theorem Layer.add (u : Layer O t ρ x c d v k) (a : Layer O t ρ y f g w z) :
    Layer O t ρ (x+y) (c+f) (d+g) (v+w) (k+z) := by
  refine ⟨u.at0.add a.at0,by simpa only [zero_add] using u.small.add a.small,?_⟩
  convert u.rate.add a.rate using 1
  ring

theorem Layer.sub (u : Layer O t ρ x c d v k) (a : Layer O t ρ y f g w z) :
    Layer O t ρ (x-y) (c-f) (d-g) (v-w) (k-z) := by
  simpa only [sub_eq_add_neg] using u.add a.neg

theorem Layer.mul (u : Layer O t ρ x c d v k) (b : Scale O t ρ)
    (a : Layer O t ρ y f g w z) :
    Layer O t ρ (x*y) (c*f) (c*g+d*f) (v*w) (v*z+k*w) := by
  refine ⟨u.at0.mul a.at0,?_,?_⟩
  · simpa only [mul_zero,zero_mul,add_zero] using
      (u.at0.mul a.small).add (u.small.mul a.at0)
  have r := u.at0.add (b.st.mul u.small)
  rw [zero_mul,add_zero] at r
  have z0 := smulW1f u.small (O.toSubring.mul_mem (as_member a.small) b.mt)
  have m := ((r.mul a.rate).add (u.rate.mul (a.value b))).add z0
  rw [add_zero] at m
  convert m using 1
  ring

theorem Layer.square (u : Layer O t ρ x c d v k) (b : Scale O t ρ) :
    Layer O t ρ (x^2) (c^2) (2*c*d) (v^2) (2*v*k) := by
  convert u.mul b u using 1 <;> ring

theorem Layer.cube (u : Layer O t ρ x c d v k) (b : Scale O t ρ) :
    Layer O t ρ (x^3) (c^3) (3*c^2*d) (v^3) (3*v^2*k) := by
  convert (u.square b).mul b u using 1 <;> ring

theorem Layer.quartic (u : Layer O t ρ x c d v k) (b : Scale O t ρ) :
    Layer O t ρ (x^4) (c^4) (4*c^3*d) (v^4) (4*v^3*k) := by
  convert (u.square b).square b using 1 <;> ring

theorem Layer.drop (u : Layer O t ρ x c d v k)
    (sc : c=0) (sd : d=0) (sx : Reduces O (x/ρ) 0) : k=0 := by
  have r := u.rate
  rw [sc,sd,mul_zero,sub_zero,sub_zero] at r
  exact r.unique sx

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
