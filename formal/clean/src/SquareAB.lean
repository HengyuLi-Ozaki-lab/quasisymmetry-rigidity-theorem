import FinalAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SmallAB
open Polynomial

variable {F : Type} [Field F] [Algebra ℂ F] {w y : F}

theorem inj (tr : Transcendental ℂ w) : Function.Injective (aeval w : Polynomial ℂ → F) := by
  intro p q eq
  by_contra bad
  exact tr ⟨p-q,sub_ne_zero.mpr bad,by rw [map_sub,eq,sub_self]⟩

theorem rational (tr : Transcendental ℂ w) (P Q G : Polynomial ℂ)
    (hp : aeval w P ≠ 0) (h : y * aeval w P = aeval w Q)
    (e : y^2 = aeval w G) (d : G.natDegree ≤ 3) :
    ∃ u v : ℂ, y=(algebraMap ℂ F) u + (algebraMap ℂ F) v*w := by
  have g : Q^2=P^2*G := by apply inj tr;rw [map_pow,map_mul,map_pow,←h,←e,mul_pow,mul_comm]
  obtain ⟨p,eq⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (R:=Polynomial ℂ)
    (show 2 ≠ 0 by decide) (a:=P) (b:=Q)).mp ⟨_,g⟩
  have a : y = aeval w p := by
    rw [eq,map_mul,mul_comm] at h
    exact mul_left_cancel₀ hp h
  have a' : p^2=G := by apply inj tr;rw [map_pow,←a,e]
  rw [←a',natDegree_pow] at d
  have lo : p.natDegree ≤ 1 := by omega
  have dl : p.degree ≤ 1 := le_trans degree_le_natDegree (by exact_mod_cast lo)
  refine ⟨p.coeff 0,p.coeff 1,?_⟩
  conv_lhs => rw [a,eq_X_add_C_of_degree_le_one dl]
  rw [map_add,map_mul,aeval_C,aeval_X,aeval_C,add_comm]

theorem linear_of_jet (tr : Transcendental ℂ w) (a b c d s t u v : ℂ)
    (quad : y^2 = (algebraMap ℂ F) a + (algebraMap ℂ F) b*w + (algebraMap ℂ F) c*w^2 + (algebraMap ℂ F) d*w^3)
    (proj : y * ((algebraMap ℂ F) t + (algebraMap ℂ F) u*w + (algebraMap ℂ F) v*w^2) =
      6*w*((algebraMap ℂ F) a + (algebraMap ℂ F) b*w + (algebraMap ℂ F) c*w^2 + (algebraMap ℂ F) d*w^3) -
      ((algebraMap ℂ F) s+w^2)*((algebraMap ℂ F) b+2*(algebraMap ℂ F) c*w+3*(algebraMap ℂ F) d*w^2)) :
    ∃ i j : ℂ, y=(algebraMap ℂ F) i + (algebraMap ℂ F) j*w := by
  let G : Polynomial ℂ := C a + C b*Polynomial.X + C c*Polynomial.X^2 + C d*Polynomial.X^3
  let P : Polynomial ℂ := C t + C u*Polynomial.X + C v*Polynomial.X^2
  let Q : Polynomial ℂ := C 6*Polynomial.X*G - (C s+Polynomial.X^2)*(C b+C (2*c)*Polynomial.X+C (3*d)*Polynomial.X^2)
  have q : y*aeval w P = aeval w Q := by
    simpa only [P,Q,G,map_add,map_mul,map_pow,map_sub,aeval_C,aeval_X,map_ofNat] using proj
  have g : y^2=aeval w G := by simpa only [G,map_add,map_mul,map_pow,aeval_C,aeval_X] using quad
  by_cases hp : aeval w P = 0
  · have q0 : Q=0 := by apply inj tr;rw [←q,hp,mul_zero,map_zero]
    have eq : (C (3*d)*Polynomial.X^4+C (4*c)*Polynomial.X^3+C (5*b-3*s*d)*Polynomial.X^2+C (6*a-2*s*c)*Polynomial.X+C (-s*b): Polynomial ℂ)=0 := by
      rw [←q0]
      simp only [Q,G,map_mul,map_sub,map_neg,map_ofNat]
      ring
    have h (n : ℕ) := congrArg (fun f : Polynomial ℂ => f.coeff n) eq
    have z (n : ℕ) := h n
    have h (n : ℕ) := by
      have q := z n
      simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at q
      exact q
    have hd : d=0 := by simpa using h 4
    have hc : c=0 := by simpa using h 3
    have hb : b=0 := by simpa [hd] using h 2
    have ha : a=0 := by simpa [hc] using h 1
    refine ⟨0,0,?_⟩
    simp [ha,hb,hc,hd] at quad
    simp [quad]
  apply rational tr P Q G hp q g
  unfold G
  compute_degree!

end QSR.Integration.Ord.AxisField.Lower.SmallAB
