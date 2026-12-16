import Quadratic38

/-! A spanning pair over the second layer, including the reducible and
repeated-root cases of the monic quadratic. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1150000

variable {F : Type*} [Field F] [Algebra ℂ F]

private theorem inv_pair {E : IntermediateField ℂ F} {t : F} (A B : E)
    (eq : t^2 + (A:F)*t + (B:F) = 0) (a b : E) :
    ∃ c e : E, ((a:F) + (b:F)*t)⁻¹ = (c:F) + (e:F)*t := by
  let u := (a:F) - (b:F)*(A:F) - (b:F)*t
  by_cases hu : u = 0
  · have val : (a:F) + (b:F)*t = (a:F) + ((a:F)-(b:F)*(A:F)) := by
      unfold u at hu
      linear_combination -hu
    refine ⟨(a+(a-b*A))⁻¹,0,?_⟩
    rw [val]
    change _ = ((a:F) + ((a:F)-(b:F)*(A:F)))⁻¹ + 0*t
    rw [zero_mul,add_zero]
  let N := a^2 - a*b*A + b^2*B
  have prod : ((a:F)+(b:F)*t)*u = (N:F) := by
    change _ = (a:F)^2 - (a:F)*(b:F)*(A:F) + (b:F)^2*(B:F)
    unfold u
    linear_combination -(b:F)^2 * eq
  refine ⟨(a-b*A)*N⁻¹,(-b)*N⁻¹,?_⟩
  change _ = ((a:F)-(b:F)*(A:F))*(N:F)⁻¹ + (-(b:F)*(N:F)⁻¹)*t
  calc
    _ = u*((a:F)+(b:F)*t)⁻¹*u⁻¹ := by
      rw [mul_comm u, mul_assoc,mul_inv_cancel₀ hu,mul_one]
    _ = u*(N:F)⁻¹ := by rw [←prod,mul_inv,mul_assoc]
    _ = _ := by unfold u; ring

variable [CharZero F] {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

theorem third_span (ds : d f.s ∈ layer d k j 2) (top : f.TopDrop) :
    ∀ z ∈ layer d k j 3, ∃ a b : layer d k j 2, z = (a:F)+(b:F)*f.ell := by
  let E := layer d k j 2
  obtain ⟨A,B,eq⟩ := top.quadratic
  have old {z : F} (hz : z ∈ E) : ∃ a b : E, z = (a:F)+(b:F)*f.ell :=
    ⟨⟨z,hz⟩,0,by simp⟩
  intro z hz
  rw [f.third_of_radial ds] at hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => ∃ a b : E, t = (a:F)+(b:F)*f.ell)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with rfl|prev
    · exact ⟨0,1,by simp⟩
    · apply old
      unfold E
      rw [f.second_eq]
      exact IntermediateField.subset_adjoin ℂ _ prev
  · exact fun c => old (E.algebraMap_mem c)
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,e,rfl⟩
    refine ⟨a+c,b+e,?_⟩
    change _ = ((a:F)+(c:F))+((b:F)+(e:F))*f.ell
    ring
  · rintro x _ ⟨a,b,rfl⟩
    exact inv_pair A B eq a b
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,e,rfl⟩
    refine ⟨a*c-b*e*B,a*e+b*c-b*e*A,?_⟩
    change _ = (a:F)*(c:F)-(b:F)*(e:F)*(B:F) +
      ((a:F)*(e:F)+(b:F)*(c:F)-(b:F)*(e:F)*(A:F))*f.ell
    linear_combination (b:F)*(e:F) * eq

end QSR.Integration.Ord.AxisField.Fiber
