import QSR.Release2.base.t1_shifted_hessian
import QSR.Release2.base.t1_radial_hessian
import QSR.Release2.base.t1_second_order_norms

/-! Turn the physical mass, gradient and full weighted Hessian into the three
shifted flat factors used in fourth-order composition. -/
noncomputable section
namespace T1ShiftedModelEstimate
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy
open T1PhysicalMode T1RadialHessian T1SecondOrderNorms T1ProductAssembly MeasureTheory Filter Set Matrix Finset
open scoped Topology ContDiff ENNReal
open private length_sq length_cont from QSR.TokamakRadialPhase
open private coord_zero coord_cont from QSR.Release2.base.t1_second_order_norms
open private lap_off from QSR.Release2.base.t1_shifted_spatial

private def coefficient (j : Fin 3) (r b s p e : ℝ) : ℝ :=
  ![b*p^2*e^2/r^4,b*e^2/r^2,b*e^2/s^2] j

private theorem scalar_weights (τ e : ℝ) {r b c s p : ℝ} (j : Fin 3) (hr : 0<r)
    (hb : 0≤b) (hc : 0≤c) (close : c≤2*b) (hs : 0<s) (ht : 0<τ)
    (front : τ≤3*p) (back : s≤4*τ) :
    (stage τ j*(e*Real.sqrt c)/r^(2-j.val))^2 ≤ 32*coefficient j r b s p e := by
  have e0 := sq_nonneg e
  fin_cases j
  · change (τ*(e*Real.sqrt c)/r^2)^2 ≤ 32*(b*p^2*e^2/r^4)
    have le := mul_le_mul (pow_le_pow_left₀ ht.le front 2) close hc (sq_nonneg (3*p))
    have b0 := mul_nonneg hb (sq_nonneg p)
    have h := mul_le_mul_of_nonneg_right (show τ^2*c ≤ 32*(b*p^2) by nlinarith only [le,b0])
      (show 0≤e^2/r^4 by positivity)
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hc]; convert h using 1 <;> ring
  · change (1*(e*Real.sqrt c)/r^1)^2 ≤ 32*(b*e^2/r^2)
    rw [one_mul,pow_one,div_pow,mul_pow,Real.sq_sqrt hc]
    convert mul_le_mul_of_nonneg_right (show c ≤ 32*b by linarith) (show 0≤e^2/r^2 by positivity) using 1 <;> ring
  · change (τ⁻¹*(e*Real.sqrt c)/r^0)^2 ≤ 32*(b*e^2/s^2)
    have inv : (τ⁻¹)^2 ≤ 16/s^2 := by
      have h := pow_le_pow_left₀ hs.le back 2
      rw [inv_pow,← one_div]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith only [h]
    have h := mul_le_mul inv close hc (by positivity : 0≤16/s^2)
    simp only [pow_zero,div_one,mul_pow,Real.sq_sqrt hc]
    convert mul_le_mul_of_nonneg_right h e0 using 1 <;> ring

private theorem phase_agrees (N : ℕ) (k : Fin 3) (A : ℝ) (o x : V) :
    shiftedProfile ((N:ℝ)+1/4) A k (clock o x) = phi true (N+(2-k.val)+1) A o x := by
  have le : k.val ≤ 2 := by omega
  rw [phi,phase_model_shift]
  simp [shiftedProfile,Nat.cast_sub le,h,clock,time,T1ProductAssembly.radius,rdist]

/-- Single-test transfer. The only derivative input beyond the established
mass and gradient rows is the stated integral of all nine original Hessian
entries for this same test. -/
theorem shifted_coordinate_energy_of_hessian {N : ℕ} (num : 3≤N) (k : Fin 3) {A R τ : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) (tl : (N:ℝ)/2 ≤ τ) (th : τ ≤ 2*(N:ℝ)) {o : V} {u : Scalar}
    (test : TokamakPuncturedTest o R u) (j : Fin 3)
    (hessian : let n := N+(2-k.val)
      let K := radialKappa ((n:ℝ)+1/4) A o
      let φ := phi true (n+1) A o
      (∫ x, ∑ i, ∑ a, (K x*(Real.exp (φ x)*second i a u x))^2) ≤
        300000000000*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2)) :
    let H := shiftedProfile ((N:ℝ)+1/4) A k
    (∫ x,(secondWeight o τ H j x)^2*coordinateSquare j u x) ≤
      3200000^2*∫ x,(Real.exp (H (clock o x))*tokamakLaplacian u x)^2 := by
  intro H
  let n := N+(2-k.val)
  let φ := phi true (n+1) A o
  let e := fun x => Real.exp (φ x)
  let r := rdist o
  let b := fun x => 1+A*r x
  let s := fun x => (n:ℝ)+1/4-A*r x
  let p := fun x => T1PhysicalMode.slope true (n+1) A (time o x)-1
  let raw := fun j x => coefficient j (r x) (b x) (s x) (p x) (e x)*coordinateSquare j u x
  let rhs := ∫ x,(e x*tokamakLaplacian u x)^2
  have rn : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by dsimp [n]; omega)
  have rn2 : (n:ℝ) ≤ N+2 := by exact_mod_cast (show n≤N+2 by dsimp [n]; omega)
  have nr : (3:ℝ) ≤ N := by exact_mod_cast num
  have large : 3≤n := by dsimp only [n]; omega
  have capn : A*R≤(n:ℝ)/4 := by linarith
  have hr {x : V} (hx : x∈tsupport u) : 0<r x := (test.2.2 hx).1
  have ht {x : V} (hx : x∈tsupport u) : h A (time o x)=A*r x := by change A*Real.exp (-(-Real.log (r x))) = A*r x; rw [neg_neg,Real.exp_log (hr hx)]
  have slopes {x : V} (hx : x∈tsupport u) : 0<s x ∧ 0≤p x ∧ τ≤3*p x ∧ s x≤4*τ := by
    have pos := mul_nonneg amp (hr hx).le
    have small := (mul_le_mul_of_nonneg_left (test.2.2 hx).2.le amp).trans cap
    change A*r x ≤ (N:ℝ)/4 at small
    have half : A*r x/(2*(1+A*r x)) ≤ 1/2 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
    have id : p x = s x-A*r x/(2*(1+A*r x)) := by
      simp only [p,s,T1PhysicalMode.slope,if_true,T1ShiftedMode.slope,ht hx,Nat.cast_add,Nat.cast_one]; ring
    rw [id]
    dsimp only [s]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  have b0 (x : V) : 0≤b x := add_nonneg zero_le_one (mul_nonneg amp (Real.sqrt_nonneg _))
  have mass := physical_flat_gradient true large (m:=n+1) (le_refl _) amp rp capn test
  have gd {x : V} (hx : x∈tsupport u) : grad φ x ⬝ᵥ grad φ x = (p x)^2/(r x)^2 := by
    rw [(phi_properties true (n+1) amp (hr hx)).2]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← length_sq]
    change (-(p x)/(r x)^2)*((-(p x)/(r x)^2)*(r x)^2) = _
    field_simp [(hr hx).ne']; ring
  have Z (x : V) : raw 0 x = radialSum 1 A o x*(grad φ x ⬝ᵥgrad φ x)*(e x*u x)^2 := by
    by_cases hx : x∈tsupport u
    · rw [gd hx]
      change (b x*(p x)^2*(e x)^2/(r x)^4)*(u x)^2 = (b x/(r x)^2)*((p x)^2/(r x)^2)*(e x*u x)^2
      ring
    · change _*(u x)^2 = _
      simp [image_eq_zero_of_nmem_tsupport hx]
  have G (x : V) : raw 1 x = radialSum 1 A o x*(e x)^2*(grad u x⬝ᵥgrad u x) := by
    change (b x*(e x)^2/(r x)^2)*(grad u x⬝ᵥgrad u x) = (b x/(r x)^2)*(e x)^2*(grad u x⬝ᵥgrad u x); ring
  have Hess (x : V) : raw 2 x = ∑ i, ∑ a, (radialKappa ((n:ℝ)+1/4) A o x*(e x*second i a u x))^2 := by
    change (b x*(e x)^2/(s x)^2)*(∑ i, ∑ a,(second i a u x)^2) = ∑ i, ∑ a, (Real.sqrt (b x)/(s x)*(e x*second i a u x))^2
    simp only [mul_pow,div_pow,Real.sq_sqrt (b0 x),← mul_assoc,← mul_sum]; ring
  have boundraw : (∫ x, raw j x) ≤ 300000000000*rhs := by
    have nn : 0≤rhs := integral_nonneg fun _ => sq_nonneg _
    fin_cases j
    · change (∫ x,raw 0 x) ≤ _
      simp_rw [Z]
      have h : (∫ x,radialSum 1 A o x*(grad φ x⬝ᵥgrad φ x)*(e x*u x)^2) ≤ 16*rhs := mass.1
      linarith only [h,nn]
    · change (∫ x,raw 1 x) ≤ _
      simp_rw [G]
      have h : (∫ x,radialSum 1 A o x*(e x)^2*(grad u x⬝ᵥgrad u x)) ≤ 193*rhs := mass.2
      linarith only [h,nn]
    · change (∫ x,raw 2 x) ≤ _
      simp_rw [Hess]
      exact hessian
  have reg : Integrable (raw j) := by
    apply supported_integrable test.2.1 _ (fun x hx => by simp [raw,coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)])
    intro x hx
    have rc : ContinuousAt r x := (length_cont o).continuousAt
    have bc : ContinuousAt b x := continuousAt_const.add (continuousAt_const.mul rc)
    have sc : ContinuousAt s x := continuousAt_const.sub (continuousAt_const.mul rc)
    have tc : ContinuousAt (time o) x := (rc.log (hr hx).ne').neg
    have pc : ContinuousAt p x := (((weight_derivatives true (n+1) amp).2 (time o x)).2.continuousAt.comp tc).sub continuousAt_const
    have ec : ContinuousAt e x := (phi_properties true (n+1) amp (hr hx)).1.continuousAt.rexp
    apply ContinuousAt.mul _ (coord_cont test.1 j).continuousAt
    fin_cases j
    · exact (((bc.mul (pc.pow 2)).mul (ec.pow 2)).div (rc.pow 4) (pow_ne_zero _ (hr hx).ne'))
    · exact ((bc.mul (ec.pow 2)).div (rc.pow 2) (pow_ne_zero _ (hr hx).ne'))
    · exact ((bc.mul (ec.pow 2)).div (sc.pow 2) (pow_ne_zero _ (slopes hx).1.ne'))
  have cmp (x : V) : (secondWeight o τ H j x)^2*coordinateSquare j u x ≤ 32*raw j x := by
    by_cases hx : x∈tsupport u
    · have hrx := hr hx
      have ax := mul_nonneg amp hrx.le
      have hn : h A (clock o x) = A*r x := ht hx
      have curvature : deriv (deriv H) (clock o x) = A*r x+A*r x/(2*(1+A*r x)^2) := by
        have v := (shifted_profile_geometry amp ((N:ℝ)+1/4) k).2 (clock o x)
        change deriv (deriv H) (clock o x)=h A (clock o x)+h A (clock o x)/(2*(1+h A (clock o x))^2) at v
        rwa [hn] at v
      have c : 0≤1+deriv (deriv H) (clock o x) := by rw [curvature]; positivity
      have close : 1+deriv (deriv H) (clock o x) ≤ 2*b x := by
        rw [curvature]
        have le : A*r x/(2*(1+A*r x)^2) ≤ A*r x := by apply div_le_self ax; nlinarith only [ax,sq_nonneg (A*r x)]
        dsimp [b]; linarith
      have qpos : 0≤coordinateSquare j u x := by linarith only [frechet_square_le_coordinates test.1 x j,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖]
      obtain ⟨ss,_,front,back⟩ := slopes hx
      have q := scalar_weights τ (e x) j hrx (b0 x) c close ss (by linarith) front back
      have same : H (clock o x) = φ x := phase_agrees N k A o x
      unfold secondWeight; rw [same]
      exact (mul_le_mul_of_nonneg_right q qpos).trans_eq (by dsimp only [raw]; ring)
    · simp [raw,coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  have folded := integral_mono_of_nonneg (ae_of_all _ (fun x => mul_nonneg (sq_nonneg (secondWeight o τ H j x))
    (by linarith only [frechet_square_le_coordinates test.1 x j,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖]))) (reg.const_mul 32) (ae_of_all _ cmp)
  change (∫ x,(secondWeight o τ H j x)^2*coordinateSquare j u x) ≤ ∫ x,32*raw j x at folded
  rw [integral_const_mul] at folded
  have same (x : V) : H (clock o x) = φ x := phase_agrees N k A o x
  simp_rw [same]
  change _ ≤ 3200000^2*rhs
  have nn : 0≤rhs := integral_nonneg fun _ => sq_nonneg _
  linarith only [folded,boundraw,nn]

/-- A common coordinate-square constant for all three shifted profiles. -/
theorem shifted_coordinate_energy {N : ℕ} (num : 3≤N) (k : Fin 3) {A R τ : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) (tl : (N:ℝ)/2 ≤ τ) (th : τ ≤ 2*(N:ℝ)) {o : V} {u : Scalar}
    (test : TokamakPuncturedTest o R u) (j : Fin 3) :
    let H := shiftedProfile ((N:ℝ)+1/4) A k
    (∫ x,(secondWeight o τ H j x)^2*coordinateSquare j u x) ≤
      3200000^2*∫ x,(Real.exp (H (clock o x))*tokamakLaplacian u x)^2 := by
  apply shifted_coordinate_energy_of_hessian num k amp rp cap tl th test j
  have m : N≤N+(2-k.val) := by omega
  have mr : (N:ℝ)≤((N+(2-k.val):ℕ):ℝ) := by exact_mod_cast m
  exact shifted_cartesian_hessian (num.trans m) amp rp (by linarith) test

/-- All three inner physical Laplacian factors required for the fourth-order
composition, with a single constant and the same radius for every `k` and `N`. -/
theorem shifted_flat_estimates {N : ℕ} (num : 3≤N) {A R τ : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) (tl : (N:ℝ)/2 ≤ τ) (th : τ ≤ 2*(N:ℝ)) (o : V) :
    ∀ k : Fin 3, SecondOrderEstimate tokamakLaplacian o R τ 9600000 (shiftedProfile ((N:ℝ)+1/4) A k) := by
  intro k
  let H := shiftedProfile ((N:ℝ)+1/4) A k
  have sm := (shifted_profile_geometry amp ((N:ℝ)+1/4) k).1
  have hcc : Continuous (deriv (deriv H)) := by
    have hh (t : ℝ) := (shifted_profile_geometry amp ((N:ℝ)+1/4) k).2 t
    let h := fun t : ℝ => A*Real.exp (-t)
    have hc : Continuous h := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    have hn (t : ℝ) : 0≤h t := mul_nonneg amp (Real.exp_pos _).le
    have eq : deriv (deriv H) = fun t => h t+h t/(2*(1+h t)^2) := funext hh
    rw [eq]
    exact hc.add (hc.div (continuous_const.mul ((continuous_const.add hc).pow 2)) (fun t => by have non := hn t; positivity))
  have near (u : Scalar) (test : TokamakPuncturedTest o R u) (x : V) (_hx : x∈tsupport u) := (punctured_test_laplacian test).1.continuous.continuousAt (x:=x)
  have off (u : Scalar) (_test : TokamakPuncturedTest o R u) (x : V) (hx : x∉tsupport u) := lap_off hx
  have h := secondOrderEstimate_of_coordinate_energy (C:=3200000) (τ:=τ) (by norm_num) sm.continuous hcc near off
    (fun _ test j => shifted_coordinate_energy num k amp rp cap tl th test j)
  norm_num at h
  exact h

/-- Fixed geometric radius for `A=a*(N+1/4)` and `τ=N`. The hypothesis
`8*a*R≤1` does not involve an integer or a derivative order. -/
theorem shifted_flat_estimates_common_radius {N : ℕ} (num : 3≤N) {a R : ℝ} (amp : 0≤a)
    (rp : 0<R) (small : 8*a*R≤1) (o : V) :
    ∀ k : Fin 3, SecondOrderEstimate tokamakLaplacian o R N 9600000
      (shiftedProfile ((N:ℝ)+1/4) (a*((N:ℝ)+1/4)) k) := by
  have nn : (3:ℝ)≤N := by exact_mod_cast num
  have h := mul_le_mul_of_nonneg_right small (show 0≤(N:ℝ)+1/4 by linarith)
  exact shifted_flat_estimates num (by positivity) rp (by nlinarith only [h,nn]) (by linarith) (by linarith) o

#print axioms shifted_flat_estimates_common_radius
#print axioms shifted_coordinate_energy_of_hessian
#print axioms shifted_coordinate_energy
#print axioms shifted_flat_estimates
end T1ShiftedModelEstimate
