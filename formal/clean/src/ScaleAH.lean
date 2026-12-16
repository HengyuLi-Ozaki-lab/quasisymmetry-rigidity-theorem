import MotionAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI
variable {a b r z x y N : K} {A U C L₀ J : ResidueField O}


theorem reduce (co : ConstantsIn O) (rz : Reduces O z n) (nn : n≠0)
    (rr : Reduces O r 0)
    (dd : η*δ (4*z^2*r)=(2-z)*(4*z^2*r+4*z)-4*(η*δ z))
    (hm : Reduces O (N*eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)) M) :
    Reduces O (N*(η*δ z-gz z r x)) (M/4) ∧
    Reduces O (N*(η*δ r-gr z r x)) (-M/(4*n^2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have p : Reduces O (N*(η*δ z-gz z r x)) (M/4) := by
    have e := hm.div four (by norm_num)
    convert e using 1
    unfold eqM2g gz
    ring
  have den := four.mul (rz.pow 2)
  have nz : 4*n^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 nn)
  have mv : Reduces O (-(8*z*r+4)) (-4) := by
    simpa only [mul_zero,zero_add] using (((((num O 8).mul rz).mul rr).add four).neg)
  refine ⟨p,?_⟩
  have e : Reduces O (N*(η*δ r-gr z r x)*(4*z^2)) (-M) := by
    convert p.mul mv using 1
    · simp only [sq,Derivation.leibniz,smul_eq_mul,Fast.derivative_numeral δ 4] at dd
      unfold gr gz
      linear_combination N * dd
    · ring
  have v := e.div den nz
  rwa [mul_div_cancel_right₀ _ (den.nonzero nz)] at v

theorem defects (co : ConstantsIn O) (rz : Reduces O z n) (rr : Reduces O r 0)
    (p : Reduces O (N*(η*δ z-gz z r x)) (M/4))
    (q : Reduces O (N*(η*δ r-gr z r x)) (-M/(4*n^2)))
    (dx : η*δ x=y)
    (hq : Reduces O (N*eqQ2g (x-2) z (4*z^2*r+4*z) y (η*δ y)) Q) :
    let a := x-px z r
    let b := y-py z r
    Reduces O (N*(η*δ a-adot z r a b)) (6*n*(-M/(4*n^2))) ∧
    Reduces O (N*(4*(η*δ b)-bdot z r a b)) (Q+48*n*(-M/(4*n^2))) ∧
    Reduces O (N*(η*δ (r^3)-cdot z r a)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  simp only [adot,bdot,cdot,add_sub_cancel]
  obtain ⟨dx₀,dy₀,dr₀⟩ := dev z r η
  have c4 := num O 4
  have c6 := num O 6
  have c12 := num O 12
  have c24 := num O 24
  have c48 := num O 48
  have mxz := ((c6.neg.mul rr).add (c24.mul (rr.pow 2))).neg
  have mxr := ((c6.neg.mul rz).add ((c48.mul rz).mul rr)).neg
  have myz := c4.neg.mul ((c12.neg.mul rr).sub
    ((c48.mul (rz.sub (Reduces.one O))).mul (rr.pow 2)))
  have myr := c4.neg.mul ((c12.neg.mul rz).sub
    (((c48.mul rz).mul (rz.sub (num O 2))).mul rr))
  have mc := (num O 3).mul (rr.pow 2)
  refine ⟨?_,?_,?_⟩
  · rw [map_sub,mul_sub η,dx,dx₀]
    convert (p.mul mxz).add (q.mul mxr) using 1
    · unfold dpx
      push_cast
      ring
    · push_cast
      ring
  · rw [map_sub,mul_sub η,dy₀]
    convert (hq.add (p.mul myz)).add (q.mul myr) using 1
    · unfold dpy rowQ eqQ2g
      push_cast
      ring
    · push_cast
      ring
  · rw [dr₀]
    convert q.mul mc using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
