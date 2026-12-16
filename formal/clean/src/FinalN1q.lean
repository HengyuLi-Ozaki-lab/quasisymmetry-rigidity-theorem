import FirstN1q
import SecondN1q
import ErrorN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

theorem regularN1q (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O e 1) (ok : X h/k h∈O) :
    let b := bendN1q h e
    let x := corrN1q h e
    b/e∈O ∧ x/e∈O ∧ (b+8*x)/e^2∈O := by
  obtain ⟨mv,_,d,md,sq⟩ := boundedN1p r rows g ok
  obtain ⟨sb,sx,mb,mx⟩ := smallN1q g md sq
  obtain ⟨c,mc,eq⟩ := errorFormN1q r rows g mv sb
  have db := (clockN1q g).1
  obtain ⟨be,xe⟩ := firstN1q g mb mx sb sx db mc eq
  exact ⟨be,xe,secondN1q g mb mx sb sx db mc eq be xe⟩

def RegularN1q (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  let b := bendN1q h e
  let x := corrN1q h e
  b/e∈O ∧ x/e∈O ∧ (b+8*x)/e^2∈O ∧ (e*δ b+b)/e^2∈O ∧
  ∀ i j : ResidueField O, Reduces O (b/e) i → Reduces O (x/e) j → i= -8*j

theorem fixedN1q (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O) :
    RegularN1q h O := by
  obtain ⟨_,eq,_⟩ := boundedN1p r rows g ok
  subst R
  obtain ⟨be,xe,ze⟩ := regularN1q r rows g ok
  have ne := g.ne
  have db := (clockN1q g).1
  let e := (X h)⁻¹
  let b := bendN1q h e
  let x := corrN1q h e
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  refine ⟨be,xe,ze,?_,?_⟩
  · change (e*δ b+b)/e^2∈O
    rw [show e*δ b=(8-2*b)*x from db]
    convert O.toSubring.sub_mem ze (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member two) be) xe) using 1
    dsimp only [b,x,e]
    ring
  · intro i j rb rx
    have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
    have sm := smulW1f g.te ze
    have val := rb.add (eight.mul rx)
    have eq : i+8*j=0 := by
      apply val.unique
      convert sm using 1
      have nx : X h≠0 := by intro t;rw [t,inv_zero] at ne;exact ne rfl
      field_simp <;> ring
    linear_combination eq

end QSR.Integration.Ord.AxisField.Lower
