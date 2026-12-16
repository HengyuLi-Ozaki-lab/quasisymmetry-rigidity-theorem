import Assembly39

/-! One coefficient of the cubic remainder suffices. The differentiation
is in the original field, and the scale is never differentiated. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1750000

def VerticalCubic (J C : F) : Prop :=
  ∃ U V T : F, f.W 2 U ∧ f.W 2 V ∧ f.W 1 T ∧ J-C*f.m^3=U+f.s*V+f.ell*T

theorem rate_vertical (ds : f.W 1 (d f.s))
    (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    {J C u : F} (hc : C ∈ layer d k j 1) (hu : u ∈ layer d k j 1) (un : u ≠ 0)
    (dj : ∃ v t : F, f.W 3 v ∧ f.W 2 t ∧ d J = f.s*v+f.ell*t)
    (dc : ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧
      d C - u*(f.N/f.z+f.z)*f.m = a+f.s*b)
    (eq : f.VerticalCubic J C) : f.VerticalRow := by
  obtain ⟨U,V,T,hU,hV,hT,h⟩ := eq
  obtain ⟨v,t,hv,ht,hj⟩ := dj
  obtain ⟨a,b,ha,hb,he⟩ := dc
  have h2 : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have h3 : (3:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 3
  have m2 : f.W 2 (f.m^2) := by rw [pow_two]; exact W.turn.mul W.turn
  have m3 : f.W 3 (f.m^3) := by rw [pow_succ]; exact m2.mul W.turn
  have dl : f.W 3 (d f.ell) := by
    have x := ((W.left h2 (W.rad (f:=f))).mul W.jerk).div f.Nz_mem.1
    simpa only [add_sub_cancel_right] using (hr.up (show 2 ≤ 3 by decide)).sub x
  have back := (W.left h2 ((W.rad (f:=f)).mul hT)).div f.Nz_mem.1
  have low := (((hU.rate ds dl).neg.sub (ds.mul hV)).sub (hr.mul hT)).sub (W.left ha m3)
  have hrad := (hv.sub (hV.rate ds dl)).sub (W.left hb m3)
  have hjerk := ((ht.sub (W.left (mul_mem h3 hc) m2)).sub (hT.rate ds dl)).add back
  refine ⟨_,_,_,low.div hu,hrad.div hu,hjerk.div hu,?_⟩
  have q := congrArg d h
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,hj,
    show d f.m = f.ell from rfl, show f.m^3 = f.m*f.m*f.m from by ring] at q
  rw [show d C = a+f.s*b+u*(f.N/f.z+f.z)*f.m from sub_eq_iff_eq_add.mp he] at q
  rw [← mul_div_assoc f.s _ u,← mul_div_assoc f.ell _ u,← add_div,← add_div,eq_div_iff un]
  linear_combination -q

end QSR.Integration.Ord.AxisField.Fiber
