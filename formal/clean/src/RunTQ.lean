import WitnessTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open FastGe
variable {χ t v y : ResidueField O} {E x : K}
variable {p : Issue h O E j z d}

structure Run (p : Issue h O E j z d) (χ t A B₀ C : ResidueField O) : Prop where
  de : AtomAt p (δ E) 1 0
  part : E*W h=1
  ux : AtomAt p (E*X h) (-1) A
  uu : AtomAt p (E^2*k h^2) χ B₀
  ut : AtomAt p (E*torque h) t C

theorem Run.transport (g : Run p χ t A B₀ C) : d*B₀=2*χ*A := by
  have jt := g.de.mul (g.uu.euler p) p
  have expr := ((p.num 2).mul (g.de.add g.ux) p).mul g.uu p
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have nv := g.de.rx.nonzero one_ne_zero
  have dv (x : K) : δ E*deriv E x=δ x := mul_inv_cancel_left₀ nv _
  have eq : δ E*(E*deriv E (E^2*k h^2))=↑(2:ℕ)*(δ E+E*X h)*(E^2*k h^2) := by
    rw [mul_left_comm,dv,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,dk]
    ring
  rw [eq] at jt
  have v := jt.unique expr
  rw [Nat.cast_ofNat] at v
  linear_combination v

theorem Run.w (g : Run p χ t A B₀ C) : AtomAt p (E*W h) 1 0 := by
  rw [g.part]
  exact p.one

theorem advance (n : ℕ) (u : AtomAt p (E^n*x) v y)
    (v0 : AtomAt p (δ E) 1 0) :
    AtomAt p (E^(n+1)*δ x) (-(n:ResidueField O)*v) ((d-n)*y) := by
  simpa only [neg_mul,mul_zero,sub_zero] using Scale0at.shift p v0 n u

theorem climb (f : AtomAt p (δ E) 1 0) (_m : x∈intrinsic h) (v0 : AtomAt p (E*x) v y) :
    AtomAt p (E^2*δ x) (-v) ((d-1)*y) ∧
    AtomAt p (E^3*δ (δ x)) (2*v) ((d-2)*((d-1)*y)) ∧
    AtomAt p (E^4*δ (δ (δ x))) (-6*v) ((d-3)*((d-2)*((d-1)*y))) ∧
    AtomAt p (E^5*δ (δ (δ (δ x)))) (24*v) ((d-4)*((d-3)*((d-2)*((d-1)*y)))) ∧
    AtomAt p (E^6*δ (δ (δ (δ (δ x))))) (-120*v) ((d-5)*((d-4)*((d-3)*((d-2)*((d-1)*y))))) := by
  have t0 : AtomAt p (E^1*x) v y := by rw [pow_one];exact v0
  have t1 := advance 1 t0 f
  rw [Nat.cast_one,neg_mul,one_mul] at t1
  have t2 := advance 2 t1 f
  rw [Nat.cast_ofNat,neg_mul_neg] at t2
  have t3 := advance 3 t2 f
  rw [Nat.cast_ofNat,show -(3:ResidueField O)*(2*v)= -6*v by ring] at t3
  have t4 := advance 4 t3 f
  rw [Nat.cast_ofNat,show -(4:ResidueField O)*(-6*v)=24*v by ring] at t4
  have t5 := advance 5 t4 f
  rw [Nat.cast_ofNat,show -(5:ResidueField O)*(24*v)= -120*v by ring] at t5
  exact ⟨t1,t2,t3,t4,t5⟩


end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
