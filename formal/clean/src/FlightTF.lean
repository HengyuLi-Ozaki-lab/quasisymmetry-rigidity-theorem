import DerivTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


variable {p : Frame h O E s ρ d}

theorem Jet.next (j : ℕ) (z : Jet p (E^j*x) v a) (m : x∈intrinsic h)
    (e : Jet p (δ E) 1 0) :
    Jet p (E^(j+1)*δ x) (-(j:ResidueField O)*v) ((d-j)*a) := by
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

theorem frame_x (h : Ready u m) : X h∈intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact l (first_coords h).2.2.2

structure Flight (p : Frame h O E s ρ d) (i : ℂ) (χ A B C : ResidueField O) : Prop where
  hi : i^2= -1
  part : E*tilt h i=1
  ro : Jet p E 0 0
  rd : Jet p (δ E) 1 0
  inv : Jet p ((k h)⁻¹^2) 0 0
  ux : Jet p (E*X h) (-1/2) A
  uu : Jet p (E*k h^2) χ B
  uv : Jet p (shift h i) (-5*putConstant p.co i*χ/48) C

variable {i : ℂ} {χ A B C : ResidueField O} {z : Flight p i χ A B C}

theorem Flight.transport (z : Flight p i χ A B C) : d*B=2*A*χ := by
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
    Jet p (normX h E 1) (1/2) ((d-1)*A) ∧
    Jet p (normX h E 2) (-1) ((d-2)*((d-1)*A)) ∧
    Jet p (normX h E 3) 3 ((d-3)*((d-2)*((d-1)*A))) := by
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
    Jet p (turn i*E*(δ (tilt h i)+(tilt h i)^2)) 0 0 := by
  have j := ((p.lit 2).mul (p.const (m.a:ℂ))).mul z.uv
  have l := (p.const (-((m.a:ℂ)*m.b))).sub (j.mul z.inv)
  have y := ((p.const i).mul z.ro).mul l
  rw [CommonTB.law h z.hi]
  simp only [turn,map_neg,map_mul,Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at y
  exact y

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
