import At0t
import Real0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


/-- A pole of mass with finite curvature forces a singular logarithmic derivative. -/
theorem no_regular (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (ik : k h∈O) : mass h∈O := by
  by_contra out
  obtain ⟨iv,hiv,_,sm⟩ := pole_inverse out
  let B := (iv:K)
  have sb : Reduces O B 0 := ⟨iv,rfl,sm⟩
  have mm : B*mass h∈O := hiv.symm ▸ O.one_mem
  have lg : LogW1e h O 1 := by intro z hz;rw [one_mul];exact reg z hz
  have im (n : ℕ) : B*δ^[n] (mass h)∈O := by
    simpa only [one_pow,mul_one] using multW1i h lg (mass_mem h) mm n
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := ll (first_coords h).2.2.2
  have ix : X h∈O := reg _ (ll (first_coords h).1)
  have dx (n : ℕ) : δ^[n] (X h)∈O := by
    simpa only [one_pow,mul_one,one_mul] using multW1i h lg mx
      (show 1*X h∈O by rw [one_mul];exact ix) n
  have rd {z : K} (iz : z∈O) : Reduces O z _ := Reduces.self (⟨_,iz⟩:O)
  have ri (i : ℝ) : Reduces O (realInclusion i) _ := co.specialize (i:ℂ)
  have c : Reduces O (q68 h) _ := (ri m.a).mul (ri m.b)
  have z := readrest co sb (rd (im 1)) (rd (im 2)) (rd (im 3)) (rd mm)
    (ri m.a) c (rd (dx 1)) (rd (dx 2)) (ri m.lam) (ri r.K₀) (ri (r.p₂ 0))
      (ri (r.p₂ 1)) (ri (r.p₂ 2)) (rd (O.pow_mem ik 2)) (rd ix)
  have head : Reduces O (B*mass h) 1 := by rw [show B*mass h=1 from hiv];exact Reduces.one O
  have all := (head.pow 6).add (sb.mul z)
  have eq := pole (realInclusion m.a) (q68 h) (realInclusion m.lam) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (U₀ h) (mass h) (X h) (δ (X h)) (δ (δ (X h))) (δ (mass h)) (δ (δ (mass h)))
    (δ (δ (δ (mass h)))) B
  have van := actual r rows
  dsimp only at van
  rw [van,mul_zero] at eq
  have base := (show Reduces O _ 0 from eq ▸ Reduces.zero O)
  rw [one_pow, zero_mul, add_zero] at all
  exact one_ne_zero (all.unique base)

theorem mass_clock {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : k h∈O) : δ (mass h)/mass h∉O := by
  intro bd
  have e := pole_clockW0 gen rank co (mass_mem h) out
    (show 1*δ (mass h)/mass h∈O by rwa [one_mul])
  exact out (no_regular r rows co (by simpa only [one_mul] using e.1) ik)


end QSR.Integration.Ord.AxisField.Lower.Time0t

