import JetTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


variable {p : Frame h O E s ρ d}

theorem Frame.derive (p : Frame h O E s ρ d) {u : K} (m : u∈intrinsic h)
    (q : Reduces O (u/ρ) v) : Reduces O (act E u/ρ) (d*v) := by
  have rn := p.nr
  have f := p.still _ (div_mem m p.mr) (as_member q)
  have g := f.add (p.dr.mul q)
  rw [zero_add] at g
  convert g using 1
  unfold act
  rw [div_eq_mul_inv u ρ,Derivation.leibniz,Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem Jet.derive (z : Jet p x v a) (m : x∈intrinsic h) :
    Jet p (act E x) 0 (d*a) := by
  obtain ⟨c,_,k,f⟩ := z
  have mc : turn c∈intrinsic h := (intrinsic h).algebraMap_mem _
  have mc0 : δ (turn c)=0 := Derivation.map_algebraMap _ _
  have mg : gamma E x c∈intrinsic h :=
    sub_mem (mul_mem p.me (intrinsic_stable h _ m)) (sub_mem m mc)
  refine ⟨0,(map_zero _).symm,?_,?_⟩
  · have rz := O.toSubring.mul_mem (as_member f) p.rs
    rw [div_mul_div_cancel₀ p.nr] at rz
    convert O.toSubring.add_mem rz k using 1
    unfold gamma
    rw [show turn 0=0 from map_zero _]
    ring
  convert p.derive mg f using 1
  unfold gamma act
  rw [show turn 0=0 from map_zero _,map_sub,map_sub,mc0]
  ring

theorem Frame.low (p : Frame h O E s ρ d) (m : x∈intrinsic h)
    (sm : Reduces O (x/ρ) 0) : Jet p x 0 0 := by
  refine ⟨0,(map_zero _).symm,?_,?_⟩
  · have z := O.toSubring.mul_mem (as_member sm) p.rs
    rw [div_mul_div_cancel₀ p.nr] at z
    rw [show turn 0=0 from map_zero _,sub_zero]
    exact z
  have d0 := (p.derive m sm).sub sm
  rw [mul_zero,sub_zero] at d0
  rwa [gamma,show turn 0=0 from map_zero _,sub_zero,sub_div]

theorem Frame.second (p : Frame h O E s ρ d) :
    Reduces O (E^2/ρ) 0 := by
  have sm := smulW1f p.st (O.toSubring.pow_mem p.es 2)
  convert sm using 1
  rw [div_pow]
  have ns := p.ns
  have nr := p.nr
  field_simp
  ring

theorem Frame.Ejet (p : Frame h O E s ρ d)
    (de : Reduces O ((δ E-1)/ρ) 0) : Jet p E 0 0 := by
  have z := O.toSubring.mul_mem p.es (as_member p.ms)
  rw [div_mul_cancel₀ _ p.ns] at z
  refine ⟨0,(map_zero _).symm,?_,?_⟩
  · rw [show turn 0=0 from map_zero _,sub_zero]
    exact p.es
  convert smulW1f de z using 1
  rw [gamma,act,show turn 0=0 from map_zero _]
  ring

theorem Frame.deltaJet (p : Frame h O E s ρ d)
    (de : Reduces O ((δ E-1)/ρ) 0) : Jet p (δ E) 1 0 := by
  have ml : δ E-1 ∈ intrinsic h := sub_mem (intrinsic_stable h _ p.me) (one_mem _)
  have one : Jet p 1 1 0 := by simpa only [Nat.cast_one] using p.lit 1
  simpa only [sub_add_cancel,zero_add] using (p.low ml de).add one

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
