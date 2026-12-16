import ReadTQ
import LawTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (frame_x)

theorem vanish_rate (s : Scene h r O χ t) (nc : putConstant s.co χ≠0)
    (rows : FieldRows h r) (p : Issue h O (eps h) j z d)
    (g : Run p (putConstant s.co χ) (putConstant s.co t) A B₀ C) :
    A=0 ∧ B₀=0 ∧ C=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  exact vanish (s.law.map (putConstant s.co)) ((map_ne_zero φ).mpr m.a_ne) profile
    p.good (by simpa only [Nat.cast_ofNat] using p.gap 5) g.transport
    (g.readR nc r rows) (g.readH nc r rows)

theorem regular4 (s : Scene h r O χ t) (rows : FieldRows h r) :
    let D := deriv (eps h)
    Regular O D (δ (eps h)) ∧ Regular O D (eps h^2*k h^2) ∧
    Regular O D (eps h*X h) ∧ Regular O D (eps h*torque h) := by
  have nc : putConstant s.co χ≠0 := by
    apply (map_ne_zero _).mpr
    rcases s.law with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num
  let E := eps h
  let x : Fin 4 → K := ![δ E,E^2*k h^2,E*X h,E*torque h]
  let y : Fin 4 → ResidueField O := ![1,putConstant s.co χ,-1,putConstant s.co t]
  have mx : ∀ i, x i∈intrinsic h := by
    intro i
    fin_cases i
    · exact intrinsic_stable h _ s.clock.me
    · exact mul_mem (pow_mem s.clock.me 2) (pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2)
    · exact mul_mem s.clock.me (frame_x h)
    · exact mul_mem s.clock.me (torsion_mem h)
  have rx : ∀ i, Reduces O (x i) (y i) := by
    intro i
    fin_cases i
    · exact s.clock.de
    · exact s.ru
    · exact s.rx
    · exact s.rt
  have reg : ∀ i, Regular O (deriv E) (x i) := by
    apply Normal0as.regular (speed s.clock) mx rx
    intro j z q p b g
    have v : b 0=0 := freeze (χ:=χ) (t:=t) p (g 0) (g 1) (g 3) s.part nc
    have f : AtomAt p (δ E) 1 0 := v ▸ (show AtomAt p (δ E) 1 (b 0) from g 0)
    obtain ⟨a,w,k⟩ := vanish_rate (A:=b 2) (B₀:=b 1) (C:=b 3)
      s nc rows p ⟨f,s.part,g 2,g 1,g 3⟩
    intro i
    fin_cases i
    · exact v
    · exact w
    · exact a
    · exact k
  exact ⟨reg 0,reg 1,reg 2,reg 3⟩

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
