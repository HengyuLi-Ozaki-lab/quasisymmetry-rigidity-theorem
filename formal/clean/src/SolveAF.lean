import LinearAF
import ContraAF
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
namespace LastAF
open FaceZ





variable {cc r0 r1 r2 h0 h1 h2 j0 j1 j2 : ℂ}
  {ρ : K} {w A Bv C L D E nu : ResidueField O}

theorem equations (co : ConstantsIn O) (g : TangentT1 h O)
    (f : Frame h O ρ w A Bv C L nu D E)
    (hw : DiffPair68 (intrinsic h) δ O w (-putConstant co cc-w^2))
    (z : Necessary (putConstant co cc) w A Bv C L D E (putConstant co r0) (putConstant co r1) (putConstant co r2) (putConstant co h0) (putConstant co h1) (putConstant co h2) (putConstant co j0) (putConstant co j1) (putConstant co j2)) :
    Motion (intrinsic h) O (putConstant co cc) w A Bv C L D E nu
      (putConstant co (-4*h0/15-7*r0/15)) (putConstant co (-4*h1/15-7*r1/15)) (putConstant co (-4*h2/15-7*r2/15)) (putConstant co (-h0/15+2*r0/15)) (putConstant co (-h1/15+2*r1/15)) (putConstant co (-h2/15+2*r2/15)) (putConstant co (3*h0-j0+6*r0)) (putConstant co (3*h1-j1+6*r1)) (putConstant co (3*h2-j2+6*r2)) ∧
    line0 (putConstant co cc) w A Bv C L (putConstant co (3*h0-j0+6*r0)) (putConstant co (3*h1-j1+6*r1)) (putConstant co (3*h2-j2+6*r2))=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have P (z : ℂ) : DiffPair68 (intrinsic h) δ O (putConstant co z) 0 :=
    ⟨_,(intrinsic h).algebraMap_mem z,co.specialize z,by
      rw [Derivation.map_algebraMap];exact Reduces.zero O⟩
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using g.2.2.1 z hz
  obtain ⟨R,H,J⟩ := z
  unfold linR at R
  unfold linH at H
  unfold linJ at J
  refine ⟨⟨reg,P _,hw,f.ha,f.hb,f.hc,f.hl,P _,P _,P _,P _,P _,P _,P _,P _,P _,?_,?_⟩,?_⟩
  · simp only [map_add,map_sub,map_div₀,map_mul,map_neg,map_ofNat]
    linear_combination 7*R+4*H
  · simp only [map_add,map_sub,map_div₀,map_mul,map_neg,map_ofNat]
    linear_combination -2*R+H
  · unfold line0
    simp only [map_add,map_sub,map_mul,map_ofNat]
    linear_combination 2*R+H-J

theorem impossible (co : ConstantsIn O) (g : TangentT1 h O)
    (f : Frame h O ρ w A Bv C L nu D E)
    (hw : DiffPair68 (intrinsic h) δ O w (-putConstant co cc-w^2))
    (tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (nc : cc ≠ 0) (nr : 4*r0+3*cc*r2≠0)
    (z : Necessary (putConstant co cc) w A Bv C L D E (putConstant co r0) (putConstant co r1) (putConstant co r2) (putConstant co h0) (putConstant co h1) (putConstant co h2) (putConstant co j0) (putConstant co j1) (putConstant co j2)) : False := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨m,e0⟩ := equations co g f hw z
  have e1 := advance0 m e0
  have e2 := advance1 m e1
  have e3 := advance2 m e2
  have eq := projected e0 e1 e2 e3
  have n := nonzeroFull tr cc (-4*h0/15-7*r0/15) (-4*h1/15-7*r1/15) (-4*h2/15-7*r2/15) (-h0/15+2*r0/15) (-h1/15+2*r1/15) (-h2/15+2*r2/15) (3*h0-j0+6*r0) (3*h1-j1+6*r1) (3*h2-j2+6*r2) nc (by
    convert nr using 1
    ring)
  have el : L=0 := (mul_eq_zero.mp eq).resolve_left n
  have nd := nonzeroMinor tr cc
  obtain ⟨ea,eb,ec⟩ := compressed nd el e0 e1 e2
  exact f.p.nonzero ea eb ec el

end LastAF
end QSR.Integration.Ord.AxisField.Lower
