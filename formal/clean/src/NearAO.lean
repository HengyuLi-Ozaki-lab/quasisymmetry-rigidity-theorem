import Witness165
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {x y x₀ y₀ r : K}

structure Near (O : ValuationSubring K) (r x x₀ : K) : Prop where
  term : x∈O
  base : x₀∈O
  err : (x-x₀)/r∈O

theorem Near.same (r : K) (a : x∈O) : Near O r x x :=
  ⟨a,a,by rw [sub_self,zero_div];exact O.zero_mem⟩

theorem Near.nat (O : ValuationSubring K) (r : K) (k : ℕ) : Near O r (k:K) k :=
  .same _ (as_member (num O k))

theorem Near.add (a : Near O r x x₀) (b : Near O r y y₀) :
    Near O r (x+y) (x₀+y₀) := by
  refine ⟨O.toSubring.add_mem a.term b.term,O.toSubring.add_mem a.base b.base,?_⟩
  convert O.toSubring.add_mem a.err b.err using 1
  ring

theorem Near.neg (a : Near O r x x₀) : Near O r (-x) (-x₀) := by
  refine ⟨O.toSubring.neg_mem a.term,O.toSubring.neg_mem a.base,?_⟩
  convert O.toSubring.neg_mem a.err using 1
  ring

theorem Near.sub (a : Near O r x x₀) (b : Near O r y y₀) :
    Near O r (x-y) (x₀-y₀) := by
  convert a.add b.neg using 1 <;> ring

theorem Near.mul (a : Near O r x x₀) (b : Near O r y y₀) :
    Near O r (x*y) (x₀*y₀) := by
  refine ⟨O.toSubring.mul_mem a.term b.term,O.toSubring.mul_mem a.base b.base,?_⟩
  convert O.toSubring.add_mem (O.toSubring.mul_mem a.err b.base) (O.toSubring.mul_mem a.term b.err) using 1
  ring

theorem Near.pow (a : Near O r x x₀) (k : ℕ) : Near O r (x^k) (x₀^k) := by
  induction k with
  | zero => simpa using Near.same r O.one_mem
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul a

theorem Near.ofErr (g : Tangent69 h O η) (a : x₀∈O) (e : (x-x₀)/η∈O) :
    Near O η x x₀ := by
  refine ⟨?_,a,e⟩
  have m := O.toSubring.add_mem (O.toSubring.mul_mem e (as_member g.tiny)) a
  rwa [div_mul_cancel₀ _ g.ne,sub_add_cancel] at m

theorem Near.der (a : Near O r x x₀) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (mb : x₀∈intrinsic h) :
    Near O r (η*δ x) (η*δ x₀) := by
  refine ⟨g.regular _ mx a.term,g.regular _ mb a.base,?_⟩
  by_cases ne : x-x₀=0
  · rw [sub_eq_zero.mp ne,sub_self,zero_div];exact O.zero_mem
  have m := O.toSubring.mul_mem a.err (g.log _ (sub_mem mx mb))
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ ne,map_sub,mul_sub] at m
  exact m

theorem Near.cancel {k : K} (a : Near O r (k*x) (k*x₀)) (b : k⁻¹∈O) (nk : k≠0) :
    Near O r x x₀ := by
  have m := (Near.same r b).mul a
  rwa [inv_mul_cancel_left₀ nk,inv_mul_cancel_left₀ nk] at m

theorem Near.zeroOf (g : Tangent69 h O η) (e : x/η∈O) : Near O η x 0 :=
  .ofErr g O.zero_mem (by rwa [sub_zero])

end QSR.Integration.Ord.AxisField.Lower.OrderAO
