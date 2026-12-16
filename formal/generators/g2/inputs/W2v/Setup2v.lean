import Final2t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

structure Env2v (O : ValuationSubring K) (ν : ℕ → K) : Prop where
  co : ConstantsIn O
  mem : ∀ j, ν j ∈ O
  nt : ν 2 ≠ 0
  na : ν 3 ≠ 0
  nz : ν 4 ≠ 0
  it : (ν 2)⁻¹ ∈ O
  ia : (ν 3)⁻¹ ∈ O
  iz : (ν 4)⁻¹ ∈ O
  ii : ν 11 ^ 2 = -1

noncomputable def jet2v (ν : ℕ → K) (j : ℕ) : K :=
  let η := ν 0
  let P := ν 1-2
  let T := ν 2
  let S := 2*ν 3
  let z := ν 4
  let I := ν 5
  let J := ν 6
  let dI := ν 7
  let dJ := ν 8
  let ddJ := ν 9
  let w := ν 10
  let a := ν 11*ν 3
  let b := ν 12
  let l := ν 13
  let r := -(ν 11)/(2*ν 3)
  let f := f2k P (η*I)
  let k₃ := j2k P (η*I) (η*dI)
  let z₁ := z*d2k P (η*J)
  let z₂ := z*g2k P (η*I) (η*J) (η*dJ)
  let z₃ := z*i2k P (η*I) (η*J) (η*dI) (η*dJ) (η*ddJ)
  let A := S*(1-η*w)+η*z
  let w₁ := A/T-w^2-a*b
  let B := S*(P-η^2*w₁)+η*z₁
  let w₂ := (B-2*A)/T-2*η*w*w₁
  let C := S*(f-η^2*w₂)+η*z₂
  let w₃ := (C-4*B+(4-2*P)*A)/T-2*η^2*w₁^2-2*η*w*w₂
  let E := S*(k₃-η^2*w₃)+η*z₃
  if j=0 ∨ j=2 then 1 else
  if 3≤j ∧ j≤16 then ν (j+9) else
  if j=41 then w else
  if j=42 then 1 else
  if j=43 then P else
  if j=44 then f else
  if j=45 then k₃ else
  if j=52 then r*(a*l*η-a^2*η^2/T-A) else
  if j=53 then r*(2*a^2*η^2/T-B) else
  if j=54 then r*(-a^2*η^2*(4-2*P)/T-C) else
  if j=55 then r*(-a^2*η^2*(-8+12*P-2*f)/T-E) else 0

noncomputable def Finite2v : Prop :=
  ∀ (O : ValuationSubring K) (ν : ℕ → K), Env2v O ν →
    let a := ν 11*ν 3
    let S := 2*ν 3
    let z := S*ν 2/ν 4
    let L := fun (m : ℕ) (p : PackT.Data) =>
      PackT.Scale2s.sum (jet2v ν) (ν 0) (ν 2) a m p.d p.p
    let f3 := H32r a (ν 12) (ν 13) (ν 14) (ν 15) (ν 16) (ν 17) S
      (ν 1) (ν 2) (ν 10) (ν 5) (ν 6) (ν 27) z
    let f4 := H42r a (ν 12) (ν 13) (ν 14) (ν 15) (ν 16) (ν 17) S
      (ν 1) (ν 2) (ν 10) (ν 5) (ν 6) (ν 27) z
    let f5 := H52r a (ν 12) (ν 13) (ν 14) (ν 15) (ν 16) (ν 17) S
      (ν 1) (ν 2) (ν 10) (ν 5) (ν 6) (ν 27) z
    ∃ qr qd qh y : K, y ∈ O ∧
      weighted2t (ν 0) (ν 1) (S^2*(ν 2)^3) z a (ν 2)
        (L 4 PackT.dU0) (L 5 PackT.dU1) (L 5 PackT.h2s) (L 9 PackT.f2s)
        qr qd qh f3 f4 f5 = ν 0 ^ 6 * y

end QSR.Integration.Ord.AxisField.Lower
