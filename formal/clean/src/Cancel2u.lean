import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

noncomputable def outside (σ : ℕ → K) :=
  σ 11^2*((2*σ 2)^2*σ 0^3)*(2*σ 2*σ 0)^3

noncomputable def scaling (σ : ℕ → K) :=
  128*(σ 0^5*(σ 1*σ 2)^3)

noncomputable def inside (z nr nd nh nf qr qd qh : K) :=
  256*z^5*nf + -(144*(qr*nr)+(72*(qd*nd)+qh*nh))

theorem cancel (e : Env O σ) (nz : σ 4 ≠ 0) (iz : (σ 4)⁻¹ ∈ O)
    (nr nd nh nf qr qd qh f3 f4 f5 : K)
    (ok : ∃ y ∈ O, outside σ*inside (σ 4) nr nd nh nf qr qd qh +
       -(scaling σ*(σ 4^8*(σ 3^3*f3+σ 3^4*f4+σ 3^5*f5))) = σ 3^6*y) :
    ∃ y ∈ O, weighted2t (σ 3) (σ 11) ((2*σ 2)^2*σ 0^3) (2*σ 2*σ 0/σ 4) (σ 1*σ 2)
      (σ 0) nr nd nh nf (qr/σ 4^5) (qd/σ 4^5) (qh/σ 4^5) f3 f4 f5 = σ 3^6*y := by
  obtain ⟨y,my,hy⟩ := ok
  refine ⟨y*((σ 4)⁻¹)^8,O.toSubring.mul_mem my (O.toSubring.pow_mem iz _),?_⟩
  rw [←mul_assoc,←hy]
  unfold weighted2t outside inside scaling
  field_simp
  <;> ring

noncomputable def outsideD : Data :=
  ((Data.atom 11).power 2).mul (((((Data.lit 2).mul (.atom 2)).power 2).mul
    ((Data.atom 0).power 3)).mul ((((Data.lit 2).mul (.atom 2)).mul (.atom 0)).power 3))

noncomputable def scalingD : Data :=
  (Data.lit 128).mul (((Data.atom 0).power 5).mul (((Data.atom 1).mul (.atom 2)).power 3))

theorem outside_spec (σ : ℕ → K) : Correct σ (outside σ) outsideD := by
  let a := Correct.atom σ
  have c := ((a 11).power 2).mul (((((Correct.lit σ 2).mul (a 2)).power 2).mul
    ((a 0).power 3)).mul ((((Correct.lit σ 2).mul (a 2)).mul (a 0)).power 3))
  rw [Nat.cast_ofNat,← mul_assoc] at c
  exact c

theorem scaling_spec (σ : ℕ → K) : Correct σ (scaling σ) scalingD := by
  have c := (Correct.lit σ 128).mul (((Correct.atom σ 0).power 5).mul
    (((Correct.atom σ 1).mul (Correct.atom σ 2)).power 3))
  rw [Nat.cast_ofNat] at c
  exact c

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

