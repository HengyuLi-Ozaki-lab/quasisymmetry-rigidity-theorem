import Start65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

namespace Taylor65
variable {F : Type} [Field F] {O : ValuationSubring F} {t x c d y a b : F}

/-- The common increment t has to be small only in the nonlinear rule. -/
theorem constant (t : F) (hc : c ∈ O) : Taylor65 O t c c 0 := by
  refine ⟨hc,0,O.zero_mem,by ring,?_⟩
  rw [sub_zero]
  exact Reduces.zero O

theorem int (O : ValuationSubring F) (t : F) (z : ℤ) : Taylor65 O t (z:F) (z:F) 0 := by
  apply constant
  rw [← map_intCast O.subtype z]
  exact (z:O).property

theorem add (h : Taylor65 O t x c d) (g : Taylor65 O t y a b) :
    Taylor65 O t (x+y) (c+a) (d+b) := by
  obtain ⟨u,hu,rfl,ru⟩ := h.term
  obtain ⟨v,hv,rfl,rv⟩ := g.term
  refine ⟨O.toSubring.add_mem h.base g.base,u+v,O.toSubring.add_mem hu hv,by ring,?_⟩
  rw [show u+v-(d+b)=u-d+(v-b) by ring]
  simpa only [zero_add] using ru.add rv

theorem mul (h : Taylor65 O t x c d) (g : Taylor65 O t y a b) (small : Reduces O t 0) :
    Taylor65 O t (x*y) (c*a) (d*a+c*b) := by
  obtain ⟨u,hu,ex,ru⟩ := h.term
  obtain ⟨v,hv,ey,rv⟩ := g.term
  have r₁ := ru.mul (Reduces.self (⟨a,g.base⟩ : O))
  have r₂ := (Reduces.self (⟨c,h.base⟩ : O)).mul rv
  have r₃ := (small.mul (Reduces.self (⟨u,hu⟩ : O))).mul (Reduces.self (⟨v,hv⟩ : O))
  refine ⟨O.toSubring.mul_mem h.base g.base,u*a+c*v+t*u*v,
    O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem hu g.base)
      (O.toSubring.mul_mem h.base hv)) (as_member r₃),by rw [ex,ey]; ring,?_⟩
  rw [show u*a+c*v+t*u*v-(d*a+c*b)=(u-d)*a+c*(v-b)+t*u*v by ring]
  simpa only [zero_mul,mul_zero,zero_add] using (r₁.add r₂).add r₃

theorem slope_zero (h : Taylor65 O t 0 0 d) (nz : t ≠ 0) : Reduces O d 0 := by
  obtain ⟨u,_,eq,ru⟩ := h.term
  rw [zero_add] at eq
  have zu := (mul_eq_zero.mp eq.symm).resolve_left nz
  simpa only [zu,zero_sub,neg_neg,neg_zero] using ru.neg

theorem low (small : Reduces O t 0) (he : Reduces O x 0) (ratio : x/t ∈ O)
    (nt : t ≠ 0) (hy : y ∈ O) : Taylor65 O t (x^2*y) 0 0 := by
  have eq : t * ((x/t)^2*y) = x*(x/t)*y := by field_simp; ring
  refine ⟨O.zero_mem,t*((x/t)^2*y),
    O.toSubring.mul_mem (as_member small) (O.toSubring.mul_mem (O.pow_mem ratio 2) hy),?_,?_⟩
  · rw [eq,zero_add]
    field_simp
    exact Or.inl (pow_two x)
  · rw [eq,sub_zero]
    have r := (he.mul (Reduces.self (⟨x/t,ratio⟩ : O))).mul (Reduces.self (⟨y,hy⟩ : O))
    simpa only [zero_mul] using r

end Taylor65
end QSR.Integration.Ord.AxisField.Fast
