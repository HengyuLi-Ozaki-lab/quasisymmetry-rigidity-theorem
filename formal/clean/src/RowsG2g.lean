import Null2g
import CheckG2g
import TopMove2g
import NextMove2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 250000000
set_option maxRecDepth 95000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {w v t p f j : ResidueField O}

theorem vanishG2g (r : Remaining) (rows : FieldRows h r) : read55 h r comboG2g = 0 := by
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hg : read55 h r combo72 = 0 := vanish72 h r rows
  have add (x y : Term55) : read55 h r (.add x y) = read55 h r x + read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  simp only [comboG2g,P81,G81,add,sub,mul,der,hp,hg,vanish74 h r rows,
    mul_zero,map_zero,sub_zero,add_zero]

theorem rowG2g (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) (s : ℂ) :
    let x := x2g h
    let z := z2g h s
    let a := realInclusion m.a
    let b := algebraMap ℂ K s
    let y := b*x+z
    let y1 := b*δ x+δ z
    let y2 := b*δ (δ x)+δ (δ z)
    let y3 := b*δ (δ (δ x))+δ (δ (δ z))
    Reduces O (η^5*leadingG2g a x (δ x) (δ (δ x)) (δ (δ (δ x))) y y1 y2 y3 +
      η^5*trailingG2g a (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2)
        (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
        x (δ x) (δ (δ x)) (δ (δ (δ x))) y y1 y2 y3) 0 := by
  intro x z a b
  dsimp only
  have pp := small2g h r co st g hw hu ht 5 4 remG2g checkG2g
  change Reduces O (η^5*(read55 h r comboG2g -
      (read55 h r topG2g + read55 h r secondG2g))) 0 at pp
  rw [vanishG2g r rows,zero_sub,mul_neg,mul_add] at pp
  have hx : b*x+z=y2g h := add_sub_cancel _ _
  have aux (u v w : K) (eq : b*u+v=w) : b*δ u+δ v=δ w := by
    rw [← eq,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ b = 0 from Derivation.map_algebraMap _ _,mul_zero,add_zero]
  have h1 := aux _ _ _ hx
  have h2 := aux _ _ _ h1
  have h3 := aux _ _ _ h2
  obtain ⟨cx,cy⟩ := read2g h r
  obtain ⟨_,_,ww,_⟩ := readS74 h r
  change read55 h r xCode2g = x at cx
  rw [hx,h1,h2,h3,← cx,← cy,← ww]
  have out := pp.neg
  rw [neg_neg,neg_zero] at out
  exact out

theorem scaleG2g (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v) (ht : Reduces O (η*k h^2) t)
    {s : ℂ} (sq : s^2 = -4*(m.a:ℂ)^2) (b : Jet2g h O η s p f j)
    {L : K} {l z d G I : ResidueField O} (hl : Reduces O L l) (hz : Reduces O (L*z2g h s) z)
    (h1 : Reduces O (L*η*δ (z2g h s)) d) (h2 : Reduces O (L*η^2*δ (δ (z2g h s))) G)
    (h3 : Reduces O (L*η^3*δ (δ (δ (z2g h s)))) I) :
    let a := putConstant co (m.a:ℂ)
    let S := putConstant co s
    respTopG2g a S p f j z d G I + l*(8*a^4*t*(115*p+2*f-15*p^2)) = 0 := by
  have sa : (algebraMap ℂ K s)^2 = -4*(realInclusion m.a)^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have ss : (putConstant co s)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  have cast (x : ℝ) : Reduces O (realInclusion x) _ := co.specialize (x:ℂ)
  have hs := co.specialize s
  have top := transferTopG2g sa ss hs (cast m.a) b.u0 b.u1 b.u2 b.u3 hz h1 h2 h3 b.z0 b.z1 b.z2 b.z3
  have joint {n x y : K} {r : ResidueField O} (hx : Reduces O (n*x) r)
      (hy : Reduces O (n*y) 0) : Reduces O (n*(algebraMap ℂ K s*x+y)) (putConstant co s*r) := by
    rw [mul_add,mul_left_comm n]
    simpa only [add_zero] using (hs.mul hx).add hy
  have y0 := joint b.u0 b.z0
  rw [mul_one] at y0
  have low := transferSecondG2g ss (cast m.b) (cast m.lam) hw ht (cast (r.p₂ 0))
    (cast (r.p₂ 1)) (cast (r.p₂ 2)) (cast m.a) b.u0 b.u1 b.u2 b.u3 y0
    (joint b.u1 b.z1) (joint b.u2 b.z2) (joint b.u3 b.z3)
  have eq := hl.mul (rowG2g r rows co st g (as_member hw) (as_member hu) (as_member ht) s)
  rw [mul_add,mul_zero] at eq
  exact (top.add (hl.mul low)).unique eq

end QSR.Integration.Ord.AxisField.Lower
