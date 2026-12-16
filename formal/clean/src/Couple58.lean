import Base58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

include p in
theorem solve_rates (n : ℕ) (lo : 5 ≤ n) (up : n ≤ 6)
    (size : Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) (n-1) n)
    (P H X Y : Term55)
    (hp : read55 h r P = 0) (hh : read55 h r H = 0)
    (cp : small56 (n-1) n (n-1) 7 (runCode (.sub (.sub P (pairP58 n)) X)) = true)
    (ch : small56 (n-1) n (n-1) 7 (runCode (.sub (.sub H (pairH58 n)) Y)) = true)
    {U V : ResidueField O}
    (hx : Reduces O (((δ (k h))⁻¹)^(n+1)*(c.e:K)^(n-1)*read55 h r X) U)
    (hy : Reduces O (((δ (k h))⁻¹)^(n+1)*(c.e:K)^(n-1)*read55 h r Y) V) :
    ∃ i j' : ResidueField O, Reduces O (seed58 h c n (k h)) i ∧
      Reduces O (seed58 h c n (j h)) j' ∧ 8*i+U=0 ∧ 2*j'+V=0 := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  let L := ((δ (k h))⁻¹)^(n+1)*(c.e:K)^(n-1)
  have bp := bounded_tail h r p c size _ cp
  have bh := bounded_tail h r p c size _ ch
  change Reduces O (L * (read55 h r P - read55 h r (pairP58 n) - read55 h r X)) 0 at bp
  change Reduces O (L * (read55 h r H - read55 h r (pairH58 n) - read55 h r Y)) 0 at bh
  rw [hp] at bp
  rw [hh] at bh
  have x := hx.add bp
  have y := hy.add bh
  rw [add_zero] at x y
  obtain ⟨a,b,d,l⟩ := pivots h r p
  apply two_columns a b d l x y
  · rw [← pairP_read h r c n lo up]
    unfold L
    ring
  · rw [← pairH_read h r c n lo up]
    unfold L
    ring

open Lower.Left
theorem rowP_zero (rows : FieldRows h r) : read55 h r L376 = 0 :=
  (row2_0 h r).value.symm.trans (rows.1 ())

end QSR.Integration.Ord.AxisField.Fast
