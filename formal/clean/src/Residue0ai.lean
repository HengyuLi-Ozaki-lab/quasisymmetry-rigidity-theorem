import Unit0ai
import Split0ai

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
variable {f y : ResidueField O}

theorem mass_identity (r : Remaining) (rows : FieldRows h r)
    (g : Flow h O f y) : y^2+putConstant g.co (m.a:ℂ)^2=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  rcases g.roots r rows with good|branch
  · exact good
  by_cases nf : f=0
  · linear_combination branch+(2*y-f)*nf
  obtain ⟨i,ι,rot,ri,eq⟩ := root (h:=h) (m:=m) g.co (x:=y-f) branch
  have rel : y+ι*label g.co m.a=1*f := by linear_combination eq
  obtain ⟨e,u⟩ := unit_clock g nf rot ri rel
  by_cases joint : -f+2*label g.co m.a*ι=0
  · have z : y=ι*label g.co m.a := by linear_combination eq-joint
    change y^2+label g.co m.a^2=0
    linear_combination (y+ι*label g.co m.a)*z+(label g.co m.a)^2*u.sqi
  exact (u.fast r rows (.inl rfl) joint).elim

theorem roots_small {m₀ : ℕ} {g : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r)
    (co : ConstantsIn O) (ik : Reduces O (k h) 0) :
    Reduces O (K₀ h) 0 := by
  obtain ⟨f,y,v,_⟩ := incoming gen rank r rows co ik
  have q := (v.my.pow 2).add ((v.co.specialize (m.a:ℂ)).pow 2)
  rw [mass_identity r rows v] at q
  exact q

theorem unit_regular {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r)
    (g : Flow h O f y) (nf : f≠0) :
    Z₀ h∈O ∨ (f^2= -4*putConstant g.co (m.a:ℂ)^2 ∧ y=f/2) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨i,ι,rot,ri,eq⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
  obtain ⟨e,u⟩ := unit_clock g nf rot ri
    (show y+ι*label g.co m.a=0*f by rwa [zero_mul])
  by_cases joint : -(-f)+2*label g.co m.a*ι=0
  · right
    constructor
    · have z : f= -2*label g.co m.a*ι := by linear_combination joint
      change f^2= -4*label g.co m.a^2
      linear_combination (f-2*ι*label g.co m.a)*z+4*(label g.co m.a)^2*u.sqi
    · linear_combination eq-joint/2
  left
  exact rot.regular g.co (as_member g.my) (u.quiet gen rank r rows (.inl rfl) joint) (as_member ri)

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
