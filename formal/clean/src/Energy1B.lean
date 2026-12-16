import Ode1B
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack EulerAV
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 184000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

variable {L R S z Q v Y : ResidueField O}

theorem reverseLog (g : LogW1e h O η) : LogW1e h O (-η) := by
  intro x mx
  rw [neg_mul,neg_div]
  exact O.neg_mem _ (g x mx)

theorem reverseClock (a : Pair74 h O η 1 x d) : Pair74 h O (-η) 1 x (-d) := by
  obtain ⟨t,i,e,r⟩ := a
  exact ⟨t,i,e,by rw [mul_neg,neg_mul];exact r.neg⟩

theorem stat (a : Pair74 h O η 1 x 0) : Beam h O (-η) 0 x x :=
  ray (Eigen.cst (by simpa only [neg_zero] using reverseClock a))

theorem shadow (co : ConstantsIn O) (g : LogW1e h O η)
    (hc : Pair74 h O η 1 c 0) (hY : Pair74 h O η 1 Y 0)
    (hL : Pair74 h O η 1 L 0) (hR : Pair74 h O η 1 R 0) (hS : Pair74 h O η 1 S 0)
    (hz : Pair74 h O η 1 z (4*Q)) (nc : c≠0) (iQ : Q=z+c)
    (y : Q*v^2=z*Y)
    (p : (18*z-6*c)*v^2+L*z*v+(R*z+S)=0) :
    Y=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have w : (18*z-6*c)*z*Y+(R*z+S)*Q= -(L*z*v*Q) := by
    linear_combination Q*p-(18*z-6*c)*y
  have eq : ((18*z-6*c)*z*Y+(R*z+S)*Q)^2-L^2*Y*z^3*Q=0 := by
    rw [w]
    linear_combination L^2*z^2*Q*y
  have hQ : Eigen h O (-η) (-1) Q := by
    unfold Eigen
    convert reverseClock (hz.add hc) using 1
    rw [iQ]
    push_cast
    ring
  have q := ray hQ
  have t := stat hc
  have s : Beam h O (-η) 0 z (-c) := by
    convert t.neg.addLow q (by decide) using 1
    rw [iQ]
    ring
  have M := (((ray (Eigen.lit h O (-η) 18)).mul s).minus
    ((ray (Eigen.lit h O (-η) 6)).mul t))
  have a := ((M.mul s).mul (stat hY)).addLow ((((stat hR).mul s).add (stat hS)).mul q) (by decide)
  have b := ((((stat hL).pow 2).mul (stat hY)).mul (s.pow 3)).mul q
  have x := (a.pow 2).subLow b (by decide)
  have u := x.void co (reverseLog g) eq
  have r : (24*c^2*Y)^2=0 := by linear_combination u
  by_contra ny
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nc)) ny) r

theorem tail (co : ConstantsIn O) (g : LogW1e h O η)
    (hR : Pair74 h O η 1 R 0) (hS : Pair74 h O η 1 S 0)
    (hz : Pair74 h O η 1 z (4*Q)) (nQ : Q≠0)
    (e : R*z+S=0) :
    R=0 ∧ S=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := ((hR.times hz).add hS).zeroLogW1e g e
  have v : R*(4*Q)=0 := by simpa using u
  have d := (mul_eq_zero.mp v).resolve_right (mul_ne_zero (by norm_num) nQ)
  exact ⟨d,by simpa [d] using e⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1
