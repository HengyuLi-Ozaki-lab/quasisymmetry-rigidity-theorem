import Assembly62
import Codes63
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
noncomputable def pivotA63 : K :=
  8*(k h)^6*((δ (k h))⁻¹*read55 h r slope58)

noncomputable def pivotB63 : K :=
  2*(k h)^8*((δ (k h))⁻¹*read55 h r twist58)

noncomputable def pivotC63 : K :=
  2*(k h)^5*((δ (k h))⁻¹*read55 h r twist58)

noncomputable def pivotD63 : K :=
  2*(k h)^9*((δ (k h))⁻¹*read55 h r slope58)

include p in
theorem pivots63 :
    Reduces O (pivotA63 h r) 8 ∧ Reduces O (pivotB63 h r) 0 ∧
    Reduces O (pivotC63 h r) 0 ∧ Reduces O (pivotD63 h r) 2 := by
  have k1 : Reduces O ((δ (k h))⁻¹*δ (k h)) 1 := by
    rw [inv_mul_cancel₀ p.nonzero]
    exact Reduces.one O
  have a : Reduces O (realInclusion m.a) _ := p.base.specialize (m.a:ℂ)
  have b : Reduces O (realInclusion m.b) _ := p.base.specialize (m.b:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using p.base.specialize (8:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using p.base.specialize (2:ℂ)
  have s : Reduces O ((δ (k h))⁻¹*read55 h r slope58) 1 := by
    change Reduces O (_ * (δ (k h)-realInclusion m.a*k h*j h)) _
    rw [mul_sub]
    simpa only [zero_mul,sub_zero] using k1.sub (p.small.mul ((a.mul p.curv).mul p.shear))
  have t : Reduces O ((δ (k h))⁻¹*read55 h r twist58) 0 := by
    have w := p.small.mul (((p.curv.pow 4).mul ((p.rate.add b).add (a.mul (p.shear.pow 2)))).sub a)
    rw [zero_mul] at w
    exact w
  exact ⟨by simpa using (eight.mul (p.curv.pow 6)).mul s,
    by simpa using (two.mul (p.curv.pow 8)).mul t,
    by simpa using (two.mul (p.curv.pow 5)).mul t,
    by simpa using (two.mul (p.curv.pow 9)).mul s⟩

theorem pairP_read63 :
    ((δ (k h))⁻¹)^(7+1)*(c.e:K)^(7-1)*read55 h r (pairP63) =
    pivotA63 h r*seed58 h c 7 (k h) + pivotB63 h r*seed58 h c 7 (j h) := by
  have v : read55 h r (pairP63) =
      8*(k h)^6*read55 h r slope58*δ^[7] (k h) +
      2*(k h)^8*read55 h r twist58*δ^[7] (j h) := by
    rfl
  rw [v]
  unfold pivotA63 pivotB63 seed58
  ring

theorem pairH_read63 :
    ((δ (k h))⁻¹)^(7+1)*(c.e:K)^(7-1)*read55 h r (pairH63) =
    pivotD63 h r*seed58 h c 7 (j h) - pivotC63 h r*seed58 h c 7 (k h) := by
  have v : read55 h r (pairH63) =
      2*(k h)^9*read55 h r slope58*δ^[7] (j h) -
      2*(k h)^5*read55 h r twist58*δ^[7] (k h) := by
    rfl
  rw [v]
  unfold pivotD63 pivotC63 seed58
  ring

include p in
theorem solve_rates63
    (size : Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) (7-1) 7)
    (P H X Y : Term55)
    (hp : read55 h r P = 0) (hh : read55 h r H = 0)
    (cp : small56 (7-1) 7 (7-1) 7 (runCode (.sub (.sub P (pairP63)) X)) = true)
    (ch : small56 (7-1) 7 (7-1) 7 (runCode (.sub (.sub H (pairH63)) Y)) = true)
    {U V : ResidueField O}
    (hx : Reduces O (((δ (k h))⁻¹)^(7+1)*(c.e:K)^(7-1)*read55 h r X) U)
    (hy : Reduces O (((δ (k h))⁻¹)^(7+1)*(c.e:K)^(7-1)*read55 h r Y) V) :
    ∃ i j' : ResidueField O, Reduces O (seed58 h c 7 (k h)) i ∧
      Reduces O (seed58 h c 7 (j h)) j' ∧ 8*i+U=0 ∧ 2*j'+V=0 := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  let L := ((δ (k h))⁻¹)^(7+1)*(c.e:K)^(7-1)
  have bp := bounded_tail h r p c (n:=7) size _ cp
  have bh := bounded_tail h r p c (n:=7) size _ ch
  change Reduces O (L * (read55 h r P - read55 h r (pairP63) - read55 h r X)) 0 at bp
  change Reduces O (L * (read55 h r H - read55 h r (pairH63) - read55 h r Y)) 0 at bh
  rw [hp] at bp
  rw [hh] at bh
  have x := hx.add bp
  have y := hy.add bh
  rw [add_zero] at x y
  obtain ⟨a,b,d,l⟩ := pivots63 h r p
  apply two_columns a b d l x y
  · rw [← pairP_read63 h r c]
    unfold L
    ring
  · rw [← pairH_read63 h r c]
    unfold L
    ring

end QSR.Integration.Ord.AxisField.Fast
