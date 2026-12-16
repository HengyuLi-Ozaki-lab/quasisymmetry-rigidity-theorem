import RegSolve

/-! Low-jet regularity of the tangential contraction. The parameter a
is fixed, so division by it is scalar multiplication even at a = 0. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {c : Coeff} {r : Remaining} {z : Pair} {x : Jet}

variable {y : Low}

theorem sm_middle_fixed (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (middle c) y := by
  unfold middle
  simp only [← div_div]
  exact (((sm_M (c:=c) hk).div_const 2).div_const c.a).div sm_k hk

theorem sm_b123 (hk : k y ≠ 0) :
    ContDiffAt ℝ ∞ (b1 c) y ∧ ContDiffAt ℝ ∞ (b2 c) y ∧ ContDiffAt ℝ ∞ (b3 c) y := by
  have ak := sm_k (y:=y)
  have aj := sm_j (y:=y)
  have ad := sm_d (y:=y)
  have at0 := sm_tau (c:=c) hk
  have au0 := sm_u₀ (c:=c) hk
  have au1 := sm_u₁ (c:=c) hk
  have au2 := sm_u₂ (c:=c) hk
  have av0 := sm_v₀ (c:=c) hk
  have av1 := sm_v₁ (c:=c) hk
  have at1 := sm_t₁ (c:=c) hk
  have at2 := sm_t₂ (c:=c) (y:=y)
  have aU0 := sm_U₀ (c:=c) hk
  have aV0 := sm_V₀ (c:=c) hk
  have aW0 := sm_W₀ (c:=c) hk
  have aV1 := sm_V₁ (c:=c) hk
  have aW1 := sm_W₁ (c:=c) hk
  have aZ1 := sm_Z₁ (c:=c) (y:=y)
  have amid := sm_middle_fixed (c:=c) hk
  refine ⟨?_,?_,?_⟩
  · unfold b1
    fun_prop (disch := simp [hk])
  · unfold b2
    fun_prop (disch := simp [hk])
  · unfold b3
    fun_prop (disch := simp [hk])

theorem sm_CEL (hk : k y ≠ 0) :
    ContDiffAt ℝ ∞ (C c) y ∧ ContDiffAt ℝ ∞ (E c) y ∧ ContDiffAt ℝ ∞ (L c) y := by
  have ak := sm_k (y:=y)
  have aj := sm_j (y:=y)
  have ad := sm_d (y:=y)
  have ae := sm_e (y:=y)
  have au1 := sm_u₁ (c:=c) hk
  have au2 := sm_u₂ (c:=c) hk
  have av0 := sm_v₀ (c:=c) hk
  have av1 := sm_v₁ (c:=c) hk
  have adw := sm_dw (c:=c) hk
  have axr := sm_xr (c:=c) hk
  have ax0 := sm_x₀ (c:=c) hk
  have amid := sm_middle_fixed (c:=c) hk
  refine ⟨?_,?_,?_⟩
  · unfold C
    fun_prop (disch := simp [hk])
  · unfold E
    fun_prop (disch := simp [hk])
  · unfold L
    fun_prop (disch := simp [hk])

theorem sm_baseG (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (baseG c) y := by
  obtain ⟨h1,h2,h3⟩ := sm_b123 (c:=c) hk
  obtain ⟨hc,he,hl⟩ := sm_CEL (c:=c) hk
  have ak := sm_k (y:=y)
  have aj := sm_j (y:=y)
  unfold baseG cov
  fun_prop (disch := simp [hk])

end QSR.Integration.Ord.Lead
