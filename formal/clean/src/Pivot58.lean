import Inputs56
import Codes58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-! Solve the two equations in the field before taking any residues
of the two unknowns. -/
theorem two_columns {F : Type} [Field F] {O : ValuationSubring F} [CharZero (ResidueField O)]
    {x y a b c d r s : F} {u v : ResidueField O}
    (ha : Reduces O a 8) (hb : Reduces O b 0) (hc : Reduces O c 0) (hd : Reduces O d 2)
    (hr : Reduces O r u) (hs : Reduces O s v)
    (p : a*x+b*y+r=0) (q : d*y-c*x+s=0) :
    ∃ i j : ResidueField O, Reduces O x i ∧ Reduces O y j ∧
    8*i+u=0 ∧ 2*j+v=0 := by
  have det := (ha.mul hd).add (hb.mul hc)
  have nz : (8:ResidueField O)*2+0*0 ≠ 0 := by norm_num
  have nd := det.nonzero nz
  have t := ((hb.mul hs).sub (hd.mul hr)).div det nz
  have l := ((hc.mul hr).add (ha.mul hs)).neg.div det nz
  have ex : (b*s-d*r)/(a*d+b*c) = x := by
    apply (div_eq_iff nd).mpr
    linear_combination b*q-d*p
  have ey : -(c*r+a*s)/(a*d+b*c) = y := by
    apply (div_eq_iff nd).mpr
    linear_combination -c*p-a*q
  rw [ex] at t
  rw [ey] at l
  refine ⟨_,_,t,l,?_,?_⟩ <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))
noncomputable def seed58 (n : ℕ) (x : K) : K :=
  ((δ (k h))⁻¹)^n * (c.e:K)^(n-1) * δ^[n] x

noncomputable def pivotA : K :=
  8*(k h)^5*((δ (k h))⁻¹*read55 h r slope58)

noncomputable def pivotB : K :=
  2*(k h)^7*((δ (k h))⁻¹*read55 h r twist58)

noncomputable def pivotC : K :=
  2*(k h)^4*((δ (k h))⁻¹*read55 h r twist58)

noncomputable def pivotD : K :=
  2*(k h)^8*((δ (k h))⁻¹*read55 h r slope58)

include p in
theorem pivots :
    Reduces O (pivotA h r) 8 ∧ Reduces O (pivotB h r) 0 ∧
    Reduces O (pivotC h r) 0 ∧ Reduces O (pivotD h r) 2 := by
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
  exact ⟨by simpa using (eight.mul (p.curv.pow 5)).mul s,
    by simpa using (two.mul (p.curv.pow 7)).mul t,
    by simpa using (two.mul (p.curv.pow 4)).mul t,
    by simpa using (two.mul (p.curv.pow 8)).mul s⟩

theorem pairP_read (n : ℕ) (low : 5 ≤ n) (high : n ≤ 6) :
    ((δ (k h))⁻¹)^(n+1)*(c.e:K)^(n-1)*read55 h r (pairP58 n) =
    pivotA h r*seed58 h c n (k h) + pivotB h r*seed58 h c n (j h) := by
  have v : read55 h r (pairP58 n) =
      8*(k h)^5*read55 h r slope58*δ^[n] (k h) +
      2*(k h)^7*read55 h r twist58*δ^[n] (j h) := by
    interval_cases n <;> rfl
  rw [v]
  unfold pivotA pivotB seed58
  ring

theorem pairH_read (n : ℕ) (low : 5 ≤ n) (high : n ≤ 6) :
    ((δ (k h))⁻¹)^(n+1)*(c.e:K)^(n-1)*read55 h r (pairH58 n) =
    pivotD h r*seed58 h c n (j h) - pivotC h r*seed58 h c n (k h) := by
  have v : read55 h r (pairH58 n) =
      2*(k h)^8*read55 h r slope58*δ^[n] (j h) -
      2*(k h)^4*read55 h r twist58*δ^[n] (k h) := by
    interval_cases n <;> rfl
  rw [v]
  unfold pivotD pivotC seed58
  ring

end QSR.Integration.Ord.AxisField.Fast
