import Decode1AL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

theorem extract {σ : ℕ → K} (e : Env O σ) {η E a b c : K} (ne : η ≠ 0) (le : η∈O)
    (eq : 2*σ 2*σ 0 = E*σ 4) (nz : σ 4 ≠ 0) (iz : (σ 4)⁻¹∈O)
    (ca : Correct σ a strip3AI) (cb : Correct σ b strip4AI)
    (ic : c∈O) (proj : (a+η*b+η^2*c)/η^3∈O) :
    let x := σ 11
    let y := σ 5-(σ 11-2)*σ 11
    let z := σ 6+σ 11
    let t := σ 0
    let L := 2*σ 2/σ 0^2
    let J := σ 1*(σ 14-4*σ 13)/2
    let H := σ 1*σ 13/2
    (8*E*pC x y z E+η*qC x y z E t (σ 10) L J H)/η^2 ∈ O := by
  let h₀ := pC (σ 11) (σ 5-(σ 11-2)*σ 11) (σ 6+σ 11) E
  let h₁ := qC (σ 11) (σ 5-(σ 11-2)*σ 11) (σ 6+σ 11) E (σ 0) (σ 10)
    (2*σ 2/σ 0^2) (σ 1*(σ 14-4*σ 13)/2) (σ 1*σ 13/2)
  let G := -12288*σ 1*σ 0^5*σ 2^2*σ 4^7
  have ra := decode0 e eq ca
  have rb := decode1 e eq cb
  change 1*a = -12288*σ 1*σ 0^5*σ 2^2*(σ 4^6*h₀) at ra
  change 8*(2*σ 2*σ 0)*b = -12288*σ 1*σ 0^5*σ 2^2*(σ 4^7*h₁) at rb
  have r0 : 8*(2*σ 2*σ 0)*a = G*(8*E*h₀) := by
    rw [one_mul] at ra
    rw [ra,eq]
    unfold G
    ring
  have r1 : 8*(2*σ 2*σ 0)*b = G*h₁ := by rw [rb]; unfold G;ring
  have mem : (a+η*b)/η^2∈O := by
    convert O.toSubring.sub_mem (O.toSubring.mul_mem le proj) ic using 1
    field_simp
    <;> ring
  have p : G*((8*E*h₀+η*h₁)/η^2) ∈ O := by
    have ee : G*((8*E*h₀+η*h₁)/η^2)=8*(2*σ 2*σ 0)*((a+η*b)/η^2) := by
      rw [←mul_div_assoc,←mul_div_assoc,mul_add,r0.symm,mul_left_comm G η,r1.symm]
      ring
    rw [ee]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem O.toSubring 8)
      (O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem O.toSubring 2) (e.integral _))
        (e.integral _))) mem
  have iG : (-12288:K)⁻¹ ∈ O := by simpa only [map_inv₀,map_neg,map_ofNat] using e.co ((-12288:ℂ)⁻¹)
  have U : (-12288:K)⁻¹*(-σ 1)*(basis σ)⁻¹^5*σ 2^3*(σ 4)⁻¹^7 ∈ O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem iG (O.toSubring.neg_mem (e.integral _))) (O.pow_mem e.unit 5))
      (O.pow_mem (e.integral _) _)) (O.pow_mem iz 7)
  have key : (-12288:K)⁻¹*(-σ 1)*(basis σ)⁻¹^5*σ 2^3*(σ 4)⁻¹^7 * G=1 := by
    have h := e.nz
    change σ 0*σ 2 ≠ 0 at h
    have t0 := left_ne_zero_of_mul h
    have t2 := right_ne_zero_of_mul h
    rw [show (1:K) = -(σ 1)^2 by rw [e.sq,neg_neg]]
    unfold G basis
    field_simp
    <;> ring
  have pp := O.toSubring.mul_mem U p
  rw [←mul_assoc,key,one_mul] at pp
  exact pp

end QSR.Integration.Ord.AxisField.Lower.TestAL
