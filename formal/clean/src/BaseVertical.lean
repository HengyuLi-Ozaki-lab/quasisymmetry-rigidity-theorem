import Delta

/-! Variation of all quadratic position entries in the vertical direction
of the space of second jets. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open scoped ContDiff

variable (c : Coeff) (y : Low) (z : Pair) (t : ℝ)

theorem up_k : k (up y z t) = k y := rfl
theorem up_j : j (up y z t) = j y := rfl
theorem up_d : d (up y z t) = d y := rfl
theorem up_e : e (up y z t) = e y := rfl
theorem up_i : i (up y z t) = i y + t*z.1 := rfl
theorem up_f : f (up y z t) = f y + t*z.2 := rfl
theorem up_g : g c (up y z t) = g c y := rfl
theorem up_tau : tau c (up y z t) = tau c y := rfl
theorem up_U₀ : U₀ c (up y z t) = U₀ c y := rfl
theorem up_V₀ : V₀ c (up y z t) = V₀ c y := rfl
theorem up_W₀ : W₀ c (up y z t) = W₀ c y := rfl
theorem up_V₁ : V₁ c (up y z t) = V₁ c y := rfl
theorem up_W₁ : W₁ c (up y z t) = W₁ c y := rfl
theorem up_Z₁ : Z₁ c (up y z t) = Z₁ c y := rfl
theorem up_t₀ : t₀ c (up y z t) = t₀ c y := rfl
theorem up_t₁ : t₁ c (up y z t) = t₁ c y := rfl
theorem up_t₂ : t₂ c (up y z t) = t₂ c y := rfl

theorem up_u0 (hk : k y ≠ 0) : u₀ c (up y z t) = u₀ c y + t * u0 y z := by
  simp only [u₀,dt₀,u0,up_k,up_j,up_d,up_e,up_f,up_i,up_U₀,up_V₀,up_V₁,up_t₁]
  field_simp
  ring

theorem up_u1 (hk : k y ≠ 0) : u₁ c (up y z t) = u₁ c y + t * u1 y z := by
  simp only [u₁,dt₁,u1,up_k,up_j,up_d,up_e,up_f,up_i,up_U₀,up_V₀,up_W₀,up_V₁,
    up_W₁,up_Z₁,up_t₀,up_t₂]
  field_simp
  ring

theorem up_u2 (hk : k y ≠ 0) : u₂ c (up y z t) = u₂ c y + t * u2 z := by
  simp only [u₂,dt₂,u2,up_k,up_j,up_d,up_e,up_i,up_W₀,up_W₁,up_Z₁,up_t₁]
  field_simp
  ring

theorem up_v0 (hk : k y ≠ 0) : v₀ c (up y z t) = v₀ c y + t * v0 y z := by
  rw [v₀,up_k,up_u0 _ _ _ _ hk,up_j,up_u1 _ _ _ _ hk,v₀,v0]
  ring

theorem up_v1 (hk : k y ≠ 0) : v₁ c (up y z t) = v₁ c y + t * v1 y z := by
  rw [v₁,up_k,up_u1 _ _ _ _ hk,up_j,up_u2 _ _ _ _ hk,v₁,v1]
  ring

theorem up_pre (hk : k y ≠ 0) :
    pre c (up y z t) = pre c y + t * (-u1 y z / k y - k y*j y*v0 y z) := by
  simp only [pre,up_k,up_j,up_u1 _ _ _ _ hk,up_v0 _ _ _ _ hk]
  ring

theorem middle_total (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    middle c y = (total c y - pre c y)/(2*k y) := by
  unfold middle total rho
  field_simp
  ring_nf; simp

theorem up_total (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    total c (up y z t) = total c y + t * pr c y z := by
  rw [principal c (up y z t) ha hk,principal c y ha hk,up_i,up_f,pr]
  rw [show reduced c (up y z t) = reduced c y from rfl,
      show P c (up y z t) = P c y from rfl, show Q c (up y z t) = Q c y from rfl]
  ring

theorem up_vh (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    middle c (up y z t) = middle c y + t * vh c y z := by
  rw [middle_total c (up y z t) ha hk,middle_total c y ha hk,up_total _ _ _ _ ha hk,
    up_pre _ _ _ _ hk,up_k,vh]
  ring

theorem primitive {F : Low → ℝ} {D : ℝ} (sm : ContDiffAt ℝ ∞ F y)
    (lin : ∀ r : ℝ, F (up y z r) = F y + r*D) :
    fderiv ℝ F y (0,0,z) = D := by
  have w : up y z 0 = y := by simp [up]
  have a : HasDerivAt (fun t : ℝ => i y+t*z.1) z.1 0 := by
    simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const z.1).const_add (i y))
  have b : HasDerivAt (fun t : ℝ => f y+t*z.2) z.2 0 := by
    simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const z.2).const_add (f y))
  have du : HasDerivAt (up y z) (0,0,z) 0 :=
    (hasDerivAt_const 0 y.1).prodMk ((hasDerivAt_const 0 y.2.1).prodMk (a.prodMk b))
  have q := sm.differentiableAt (by decide)
  rw [← w] at q
  have h := q.hasFDerivAt.comp_hasDerivAt 0 du
  rw [w] at h
  apply h.unique
  rw [show F ∘ up y z = (fun r => F y + r*D) from funext lin]
  simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const D).const_add (F y))

theorem du0 (hk : k y ≠ 0) : fderiv ℝ (u₀ c) y (0,0,z) = u0 y z :=
  primitive y z (sm_u₀ hk) (fun r => up_u0 c y z r hk)
theorem du1 (hk : k y ≠ 0) : fderiv ℝ (u₁ c) y (0,0,z) = u1 y z :=
  primitive y z (sm_u₁ hk) (fun r => up_u1 c y z r hk)
theorem du2 (hk : k y ≠ 0) : fderiv ℝ (u₂ c) y (0,0,z) = u2 z :=
  primitive y z (sm_u₂ hk) (fun r => up_u2 c y z r hk)
theorem dv0 (hk : k y ≠ 0) : fderiv ℝ (v₀ c) y (0,0,z) = v0 y z :=
  primitive y z (sm_v₀ hk) (fun r => up_v0 c y z r hk)
theorem dv1 (hk : k y ≠ 0) : fderiv ℝ (v₁ c) y (0,0,z) = v1 y z :=
  primitive y z (sm_v₁ hk) (fun r => up_v1 c y z r hk)
theorem dvh (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    fderiv ℝ (middle c) y (0,0,z) = vh c y z :=
  primitive y z (sm_middle ha hk) (fun r => up_vh c y z r ha hk)

end QSR.Integration.Ord.Lead.Var
