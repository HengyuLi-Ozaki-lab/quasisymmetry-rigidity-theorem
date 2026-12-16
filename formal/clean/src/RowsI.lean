import ReadI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChangeI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open First2y
def ObservationsN (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (n w t : ResidueField O) : Prop :=
  let I := putConstant co (-s/2)
  let A := ampN h s
  let d := shiftN h s
  ∃ r j u x y z : K,
    Reduces O r (G30 n) ∧ Reduces O j (G11 n) ∧ Reduces O u (G02 n w t I) ∧
    Reduces O x (C30 n t) ∧ Reduces O y (C11 n t) ∧ Reduces O z (C02 n w t I) ∧
    r*d^3+j*(d*A)+u*A^2=0 ∧ x*d^3+y*(d*A)+z*A^2=0

def ThirdN (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (w t : ResidueField O) : Prop :=
  let I := putConstant co (-s/2)
  let j := 7077888*w/t
  ∃ (C R : K) (c₁ c₂ b : ResidueField O),
    Reduces O C j ∧ Reduces O R b ∧
    C*(centreN h s-2)+ampN h s*R=0 ∧
    Pair74 h O (X h)⁻¹ 1 c₁ 0 ∧ Pair74 h O (X h)⁻¹ 1 c₂ 0 ∧
    t^3*b = -j*(69*t^3+c₁*t^2+c₂*t-384*I)

theorem readN (nt : t≠0) (nw : w≠0) (nn : n≠0) (np : n+1≠0)
    (sa : Reduces O (ampN h s) 0) (na : ampN h s ≠ 0)
    (rels : ObservationsN h O co s n w t) :
    n=2 ∧ Reduces O (shiftN h s / ampN h s)
      (1024*putConstant co (-s/2)/t^3+16-64*w/t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨r,j,u,x,y,z,hr,hj,hu,hx,hy,hz,G,C⟩ := rels
  obtain ⟨H,hd,hG,hC⟩ := solve sa na hr hj hu hx hy hz G C (det_ne nn np nt)
  obtain ⟨two,hh⟩ := terminal nn np nw nt hG hC
  exact ⟨two,hh ▸ hd⟩

theorem thirdN (nt : t≠0) (nw : w≠0) (na : ampN h s ≠ 0)
    (obs : ThirdN h O co s w t) :
    ∃ c₁ c₂ Y : ResidueField O, Pair74 h O (X h)⁻¹ 1 c₁ 0 ∧ Pair74 h O (X h)⁻¹ 1 c₂ 0 ∧
    Reduces O ((centreN h s-2)/ampN h s) Y ∧
    t^3*Y=69*t^3+c₁*t^2+c₂*t-384*putConstant co (-s/2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨C,R,c₁,c₂,b,cc,rr,eq,d₁,d₂,obs⟩ := obs
  have nj : 7077888*w/t≠0 := div_ne_zero (mul_ne_zero (by norm_num) nw) nt
  have nc := cc.nonzero nj
  have rate : (centreN h s-2)/ampN h s = -R/C := by
    apply (div_eq_div_iff na nc).mpr
    linear_combination eq
  refine ⟨c₁,c₂,_,d₁,d₂,rate.symm ▸ rr.neg.div cc nj,?_⟩
  apply mul_right_cancel₀ nj
  rw [mul_assoc,div_mul_cancel₀ _ nj]
  linear_combination -obs

end QSR.Integration.Ord.AxisField.Lower.ChangeI
