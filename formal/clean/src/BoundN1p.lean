import ObserveN1p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K} {R Y z d : ResidueField O}

theorem fieldRateN1p (g : MovingW0j h O e R) (md : Reduces O ((k h)⁻¹*X h) d) (nd : d≠0) :
    R=1 := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have nx := right_ne_zero_of_mul (show e*X h≠0 by rw [g.one];exact one_ne_zero)
  have dv : Reduces O (e*δ (X h)/X h) R := by
    rw [div_eq_mul_inv,←eq_inv_of_mul_eq_one_left g.one,
      show e*δ (X h)*e=e^2*δ (X h) by ring]
    exact (xjetsW1i h g.still g.me g.ne g.one g.de).1
  exact regularN1p g (l (first_coords h).2.2.2) nx dv md nd

theorem boundedN1p (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O e R)
    (ok : X h/k h∈O) :
    V76 h∈O ∧ R=1 ∧ ∃ d, Reduces O (X h/k h) d ∧ d^2= -(1/4) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨d,z,md,mz,_,iffz⟩ := (ratiosW0j r rows g g.co).1 ok
  rw [div_eq_inv_mul] at md mz
  have bound : V76 h∈O := by
    by_contra bad
    have nv : V76 h≠0 := by intro eq;rw [eq] at bad;exact bad O.zero_mem
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    obtain ⟨c,one,_,sm⟩ := pole_inverse bad
    have sg : Reduces O (V76 h)⁻¹ 0 := ⟨c,eq_inv_of_mul_eq_one_left one,sm⟩
    have mV : V76 h∈intrinsic h := vmemW1i
    obtain ⟨y,dy⟩ : ∃ y, Reduces O (e*δ (V76 h)/V76 h) y :=
      ⟨_,Reduces.self (⟨_,g.log _ mV⟩:O)⟩
    have pos := g.strict _ (inv_mem mV) (inv_ne_zero nv) sg _ (logInvW1jS nv dy)
    rw [neg_neg] at pos
    have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    exact stopN1p na g.pos pos (fieldRateN1p g md) (regularN1p g mV nv dy mz) iffz
      (observeN1p r rows g md mz (mul_ne_zero (inv_ne_zero nk) nv) dy (dropN1p g nv sg md mz iffz))
  have dd := iffz.mp (mz.unique (smulW1f g.st bound))
  have nd : d≠0 := by intro eq;rw [eq] at dd;norm_num at dd
  exact ⟨bound,fieldRateN1p g md nd,d,by rwa [div_eq_inv_mul],dd⟩

theorem torsionN1p (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (bound : V76 h∈O) : inc (torsion h)∈O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*((k h)⁻¹)^2 := by
    dsimp [V76,S74,q68,A,τ]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have ms : V76 h+2*A*τ∈O := by
    rw [s]
    exact O.toSubring.sub_mem (O.toSubring.mul_mem (co _) (co _))
      (O.toSubring.mul_mem (O.pow_mem (co _) 2) (O.pow_mem (as_member st) 2))
  have mul : 2*A*τ∈O := by
    have z := O.toSubring.sub_mem ms bound
    rwa [add_sub_cancel_left] at z
  have ra := co.specialize (m.a:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have red := two.mul ra
  have nn := mul_ne_zero (two_ne_zero : (2:ResidueField O)≠0) na
  have d := as_member ((Reduces.self (⟨_,mul⟩:O)).div red nn)
  change (2*A*τ)/(2*A)∈O at d
  rwa [mul_div_cancel_left₀ _ (red.nonzero nn)] at d

end QSR.Integration.Ord.AxisField.Lower
