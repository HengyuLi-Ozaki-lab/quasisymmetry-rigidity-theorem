import BasicTI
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
namespace CommonTI
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


variable {p : Panel h O E d}

theorem Jet.next (j : ℕ) (z : Jet p (E^j*x) v a) (m : x∈intrinsic h)
    (e : Jet p (δ E) 1 0) :
    Jet p (E^(j+1)*δ x) (-(j:ResidueField O)*v) ((1-j)*a) := by
  have q := (z.derive (mul_mem (pow_mem p.me j) m)).sub (((p.lit j).mul e).mul z)
  convert q using 1
  · unfold act
    cases j with
    | zero => rw [pow_zero,one_mul,pow_one,Nat.cast_zero];ring
    | succ j =>
      rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
      simp only [Nat.succ_sub_one,pow_succ]
      ring
  · ring
  ring

structure Flight (p : Panel h O E d) (i : ℂ) (χ A B C : ResidueField O) : Prop where
  hi : i^2= -1
  part : E*tilt h i=1
  ro : Jet p E 0 1
  rd : Jet p (δ E) 1 0
  inv : Jet p ((k h)⁻¹^2) 0 d
  ux : Jet p (E*X h) (-1/2) A
  uu : Jet p (E*k h^2) χ B
  uv : Jet p (shift h i) (-5*putConstant p.co i*χ/48) C

variable {i : ℂ} {χ A B C : ResidueField O} {z : Flight p i χ A B C}

theorem Flight.transport (z : Flight p i χ A B C) : B=2*A*χ := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have jt := z.uu.derive (mul_mem p.me (pow_mem mk 2))
  have expr := (z.rd.add ((p.lit 2).mul z.ux)).mul z.uu
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have fr := (jt.sub expr).zero_rate (by
    rw [act,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,Nat.cast_ofNat,pow_one,dk]
    ring)
  letI : CharZero (ResidueField O) := p.co.characteristic
  rw [Nat.cast_ofNat] at fr
  linear_combination fr

theorem Flight.xSequence (z : Flight p i χ A B C) :
    Jet p (normX h E 0) (-1/2) A ∧
    Jet p (normX h E 1) (1/2) ((1-1)*A) ∧
    Jet p (normX h E 2) (-1) ((1-2)*((1-1)*A)) ∧
    Jet p (normX h E 3) 3 ((1-3)*((1-2)*((1-1)*A))) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have mx := frame_x h
  have u : Jet p (E^1*X h) (-1/2) A := by rw [pow_one];exact z.ux
  have v := Jet.next 1 u mx z.rd
  rw [Nat.cast_one,show -1*(-1/2:ResidueField O)=1/2 by ring] at v
  have w := Jet.next 2 v (intrinsic_stable h _ mx) z.rd
  rw [Nat.cast_ofNat,show -2*(1/2:ResidueField O)= -1 by ring] at w
  have t := Jet.next 3 w (intrinsic_stable h _ (intrinsic_stable h _ mx)) z.rd
  rw [Nat.cast_ofNat,show -3*(-1:ResidueField O)=3 by ring] at t
  exact ⟨u,v,w,t⟩


theorem Flight.offset (z : Flight p i χ A B C) :
    Jet p (turn i*E*(δ (tilt h i)+(tilt h i)^2)) 0
      (-(putConstant p.co i)*putConstant p.co (m.a:ℂ)*putConstant p.co (m.b:ℂ)) := by
  have j := ((p.lit 2).mul (p.const (m.a:ℂ))).mul z.uv
  have l := (p.const (-((m.a:ℂ)*m.b))).sub (j.mul z.inv)
  have y := ((p.const i).mul z.ro).mul l
  rw [CommonTB.law h z.hi]
  convert y using 1
  · simp only [turn,map_neg,map_mul,Nat.cast_ofNat]
    rfl
  · ring
  simp only [map_neg,map_mul]
  ring

theorem Flight.vSequence (z : Flight p i χ A B C) :
    let u := putConstant p.co i * putConstant p.co (m.a:ℂ) * putConstant p.co (m.b:ℂ)
    Jet p (E*sh1 h i) 0 (C-u) ∧
    Jet p (E^2*sh2 h i) 0 (2*u) ∧
    Jet p (E^3*sh3 h i) 0 (-8*u) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  intro q
  have u := z.offset
  obtain ⟨_,m0,m1,m2⟩ := shiftMem h i
  have v : Jet p (E^1*sh1 h i) 0 (C-q) := by
    convert (z.uv.derive m0).add u using 1
    · rw [act,pow_one]
      linear_combination E*(offset1 h i)
    · ring
    unfold q
    ring
  have w : Jet p (E^2*sh2 h i) 0 (2*q) := by
    have t := (Jet.next 1 v m1 z.rd).sub ((p.lit 2).mul u)
    simp only [Nat.cast_one,Nat.cast_ofNat] at t
    convert t using 1
    · linear_combination E^2*(offset2 h i)-
        2*turn i*E*(δ (tilt h i)+(tilt h i)^2)*z.part
    · ring
    unfold q
    ring
  have t : Jet p (E^3*sh3 h i) 0 (-8*q) := by
    have a := (Jet.next 2 w m2 z.rd).add ((p.lit 6).mul u)
    simp only [Nat.cast_ofNat] at a
    convert a using 1
    · linear_combination E^3*(offset3 h i)+
        6*turn i*E*(δ (tilt h i)+(tilt h i)^2)*(E*tilt h i+1)*z.part
    · ring
    unfold q
    ring
  rw [pow_one] at v
  exact ⟨v,w,t⟩

theorem actual {c : ℂ} {r : Remaining} (g : CommonTF.Local h O i c) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) :
    ∃ (d A B C : ResidueField O) (p : Panel h O (eps h i) d),
      Flight p i (putConstant p.co c) A B C ∧
      Reduces O ((eps h i*k h^2-turn c)/eps h i) B := by
  obtain ⟨mx,mu,mv,_⟩ := g.small r rows xi
  obtain ⟨A,rA⟩ := EqualAD.datum _ mx
  obtain ⟨B,rB⟩ := EqualAD.datum _ mu
  obtain ⟨C,rC⟩ := EqualAD.datum _ mv
  obtain ⟨d,rd⟩ := EqualAD.datum _ g.ik
  let p : Panel h O (eps h i) d := ⟨g.clock,rd⟩
  have ne := g.clock.ne
  refine ⟨d,A,B,C,p,⟨g.hi,g.part,?_,?_,?_,?_,?_,?_⟩,rB⟩
  · refine ⟨0,(map_zero _).symm,?_⟩
    rw [turn,map_zero,sub_zero,div_self ne]
    exact Reduces.one O
  · refine ⟨1,(map_one _).symm,?_⟩
    have w := smulW1f g.clock.se g.rem
    rw [turn,map_one]
    convert w using 1
    rw [pow_two,←div_div,mul_div_cancel₀ _ ne]
  · refine ⟨0,(map_zero _).symm,?_⟩
    rw [turn,map_zero,sub_zero]
    exact rd
  · exact ⟨-1/2,by rw [map_div₀,map_neg,map_one,map_ofNat],rA⟩
  · exact ⟨c,rfl,rB⟩
  exact ⟨CommonTF.v0 i c,by rw [CommonTF.v0,map_div₀,map_mul,map_mul,map_neg,map_ofNat,map_ofNat],rC⟩

end CommonTI
end QSR.Integration.Ord.AxisField.Lower
