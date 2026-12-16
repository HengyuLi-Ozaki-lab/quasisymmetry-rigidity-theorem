import Assembly35

/-! The weight-three error is affine in the angular derivative over
the second layer. The top drop then gives an explicit monic polynomial
without choosing a place or assuming transcendence. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1400000
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    {f : Fiber d k j}

theorem W.linear_second {n : ℕ} {x : F} (hx : f.W n x) (hn : n < 4) :
    ∃ a b : layer d k j 2, x = (a:F)*f.ell+(b:F) ∧ (n < 2 → a = 0) := by
  induction hx with
  | @base x mem =>
    exact ⟨0,⟨x,layers_mono d k j (show 1 ≤ 2 by decide) mem⟩,by simp,fun _ => rfl⟩
  | rad => exact ⟨0,⟨f.s,f.sm_mem.1⟩,by simp,fun _ => rfl⟩
  | turn => exact ⟨0,⟨f.m,f.sm_mem.2⟩,by simp,fun _ => rfl⟩
  | jerk => exact ⟨1,0,by simp,by omega⟩
  | @up n m x _ le ih =>
    obtain ⟨a,b,e,p⟩ := ih (by omega)
    exact ⟨a,b,e,fun _ => p (by omega)⟩
  | add _ _ ih ig =>
    obtain ⟨a,b,e,p⟩ := ih hn
    obtain ⟨u,v,r,q⟩ := ig hn
    refine ⟨a+u,b+v,?_,fun h => by rw [p h,q h,zero_add]⟩
    rw [e,r]
    change _ = ((a:F)+(u:F))*f.ell+((b:F)+(v:F))
    ring
  | @mul n m x y _ _ ih ig =>
    obtain ⟨a,b,e,p⟩ := ih (by omega)
    obtain ⟨u,v,r,q⟩ := ig (by omega)
    refine ⟨a*v+u*b,b*v,?_,fun h => by rw [p (by omega),q (by omega)]; simp⟩
    rw [e,r]
    change _ = ((a:F)*(v:F)+(u:F)*(b:F))*f.ell+(b:F)*(v:F)
    rcases (show n < 2 ∨ m < 2 by omega) with h|h
    · rw [p h]; simp; ring
    · rw [q h]; simp; ring

theorem TopDrop.quadratic (drop : f.TopDrop) :
    ∃ a b : layer d k j 2, f.ell^2+(a:F)*f.ell+(b:F)=0 := by
  obtain ⟨a,b,e,_⟩ := W.linear_second drop (by decide)
  let v : layer d k j 2 := ⟨(f.N^2)⁻¹,
    layers_mono d k j (show 1 ≤ 2 by decide) (inv_mem (pow_mem f.Nz_mem.1 2))⟩
  let s : layer d k j 2 := ⟨f.s,f.sm_mem.1⟩
  refine ⟨(s^2-a)*v,-b*v,?_⟩
  change _ + ((f.s^2-(a:F))*(f.N^2)⁻¹)*_ + (-(b:F)*(f.N^2)⁻¹) = 0
  have hn := f.N_ne
  field_simp
  linear_combination e

open Polynomial in
theorem TopDrop.algebraic (drop : f.TopDrop) :
    IsAlgebraic (layer d k j 2) f.ell := by
  obtain ⟨a,b,e⟩ := drop.quadratic
  refine ⟨X^2+C a*X+C b,?_,?_⟩
  · intro eq
    have t := congrArg (fun p : Polynomial (layer d k j 2) => p.coeff 2) eq
    simp [coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] at t
  · simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
    exact e

end QSR.Integration.Ord.AxisField.Fiber
