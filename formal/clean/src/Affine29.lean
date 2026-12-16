import Weight29

/-! The first two steps of the filtration are the coefficient field and
the affine span of the two velocities, even in the presence of algebraic
relations among the generators. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber.W
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
  {f : Fiber d k j} {x y : F} {n : ℕ}

private theorem base_low (h : f.W n x) (hn : n = 0) : x ∈ layer d k j 1 := by
  induction h with
  | base mem => exact mem
  | rad | turn | jerk => omega
  | up _ le ih => exact ih (by omega)
  | add _ _ ih ik => exact add_mem (ih hn) (ik hn)
  | mul _ _ ih ik => exact mul_mem (ih (by omega)) (ik (by omega))

theorem base_mem (h : f.W 0 x) : x ∈ layer d k j 1 := base_low h rfl

private def LinearForm (f : Fiber d k j) (x : F) : Prop :=
  ∃ a b c : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ c ∈ layer d k j 1 ∧
    x = a+b*f.s+c*f.m

private theorem linear_left (hx : x ∈ layer d k j 1) (hy : LinearForm f y) :
    LinearForm f (x*y) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hy
  exact ⟨x*a,x*b,x*c,mul_mem hx ha,mul_mem hx hb,mul_mem hx hc,by ring⟩

private theorem affine_low (h : f.W n x) (hn : n ≤ 1) : LinearForm f x := by
  induction h with
  | @base t mem => exact ⟨t,0,0,mem,zero_mem _,zero_mem _,by simp⟩
  | rad => exact ⟨0,1,0,zero_mem _,one_mem _,zero_mem _,by simp⟩
  | turn => exact ⟨0,0,1,zero_mem _,zero_mem _,one_mem _,by simp⟩
  | jerk => omega
  | up _ le ih => exact ih (le.trans hn)
  | add _ _ ih ik =>
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := ih hn
    obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := ik hn
    exact ⟨a+u,b+v,c+w,add_mem ha hu,add_mem hb hv,add_mem hc hw,by ring⟩
  | @mul i j x y hx hy ih ik =>
    by_cases hi : i = 0
    · exact linear_left (base_low hx hi) (ik (by omega))
    rw [mul_comm x y]
    exact linear_left (base_low hy (by omega)) (ih (by omega))

theorem affine (h : f.W 1 x) :
    ∃ a b c : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ c ∈ layer d k j 1 ∧
      x = a+b*f.s+c*f.m := affine_low h le_rfl

end QSR.Integration.Ord.AxisField.Fiber.W
