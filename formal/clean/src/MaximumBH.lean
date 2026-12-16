import TransferBH
import ChoiceBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {v u : ℕ → K} {x y X Y r s : K}

structure Greatest (O : ValuationSubring K) (θ : K) (v u : ℕ → K) : Prop where
  nt : θ≠0
  close : ∀ j, Near O θ (v j) (u j)
  attain : ∃ j, θ=v j-u j

theorem greatest (O : ValuationSubring K) (iv : ∀ j, v j∈O) (iu : ∀ j, u j∈O)
    (high : ∀ j, 18≤j → v j=u j)
    (ne : v≠u) : ∃ θ, Greatest O θ v u := by
  classical
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  let f := fun j => v j-u j
  have nz : f i≠0 := sub_ne_zero.mpr h
  obtain ⟨θ,nt,_,bound,e⟩ := choice O _ nz ((Finset.range 18).image f)
  refine ⟨θ,nt,fun j => ⟨iv j,iu j,?_⟩,?_⟩
  · by_cases l : j<18
    · exact bound _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr l))
    · rw [high j (by omega),sub_self,zero_div]
      exact O.zero_mem
  · rcases e with a|a
    · exact ⟨i,a⟩
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp a
      exact ⟨j,e.symm⟩

theorem Greatest.impossible (m : Greatest O θ v u)
    (all : ∀ j, Tiny134 O θ (v j-u j)) : False := by
  obtain ⟨j,h⟩ := m.attain
  have t := all j
  rw [Tiny134,←h,div_self m.nt] at t
  exact one_ne_zero ((Reduces.one O).unique t)

structure EqualAt (O : ValuationSubring K) (θ x y : K) : Prop where
  left : x∈O
  right : y∈O
  diff : Tiny134 O θ (x-y)

theorem EqualAt.same (m : x∈O) : EqualAt O θ x x :=
  ⟨m,m,by rw [sub_self]; exact Tiny134.zero140 _ _⟩
theorem EqualAt.near (a : EqualAt O θ x y) : Near O θ x y :=
  ⟨a.left,a.right,as_member a.diff⟩
theorem EqualAt.plus (a : EqualAt O θ x y) (b : EqualAt O θ X Y) :
    EqualAt O θ (x+X) (y+Y) := by
  refine ⟨O.toSubring.add_mem a.left b.left,O.toSubring.add_mem a.right b.right,?_⟩
  rw [add_sub_add_comm];exact a.diff.add b.diff

theorem EqualAt.times (a : EqualAt O θ x y) (b : EqualAt O θ X Y) :
    EqualAt O θ (x*X) (y*Y) := by
  refine ⟨O.toSubring.mul_mem a.left b.left,O.toSubring.mul_mem a.right b.right,?_⟩
  rw [show x*X-y*Y=X*(x-y)+y*(X-Y) by ring]
  exact (a.diff.mul b.left).add (b.diff.mul a.right)

theorem EqualAt.pow (a : EqualAt O θ x y) (n : ℕ) :
    EqualAt O θ (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact EqualAt.same O.one_mem
  | succ n i => rw [pow_succ,pow_succ];exact i.times a

theorem EqualAt.strip {z : ResidueField O} (a : EqualAt O θ x y)
    (c : Reduces O x z) (n : z≠0) (m : Y∈O)
    (h : Tiny134 O θ (x*X-y*Y)) : Tiny134 O θ (X-Y) := by
  refine Tiny134.cancel ?_ c n
  rw [show x*(X-Y)=x*X-y*Y-Y*(x-y) by ring]
  exact h.sub (a.diff.mul m)

theorem EqualAt.eval (a : ∀ j, EqualAt O θ (v j) (u j)) (p : Form65) :
    EqualAt O θ (p.eval v) (p.eval u) := by
  induction p with
  | lit z => exact same (intCast_mem O.toSubring z)
  | atom i => exact a i
  | add p q hp hq => exact hp.plus hq
  | mul p q hp hq => exact hp.times hq

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
