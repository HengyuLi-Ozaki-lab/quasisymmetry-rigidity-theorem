import FinalW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 340000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
variable {x y b R : ResidueField O}
variable {η : K}

theorem stopHW0k {F : Type} [Field F] [CharZero F] {v t : F} (pv : PosIW1i v) (pt : PosIW1i t)
    (eq : -30*(-v)^2+78*(-v)*t=0) : False := by
  obtain ⟨m₀,pos,rfl⟩ := pv
  obtain ⟨n₀,pot,rfl⟩ := pt
  have nz : (30*m₀^2+78*m₀*n₀:ℚ)≠0 := by positivity
  have eq' : ((30*m₀^2+78*m₀*n₀:ℚ):F)≠0 := Rat.cast_ne_zero.mpr nz
  push_cast at eq'
  apply eq'
  linear_combination -eq

noncomputable def OrderW0k (h : Ready u m) (O : ValuationSubring K) : Prop :=
  ∀ (γ : K), γ≠0 → γ*k h∈O → γ*X h∈O → γ*V76 h∈O

theorem rateW0k (g : ClockW0j h O η R) (bd : OrderW0k h O)
    {i : K} (mi : i∈O) (ni : i≠0) (ix : (k h)⁻¹*i*X h∈O) :
    Reduces O (i*U h) 0 ∧ k h*(i*U h)∈O := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ik : (k h)⁻¹*i*k h∈O := by
    rw [mul_right_comm,inv_mul_cancel₀ nk,one_mul];exact mi
  have mv := bd _ (mul_ne_zero (inv_ne_zero nk) ni) ik ix
  let A := realInclusion m.a
  let L := realInclusion m.lam
  have ma : A∈O := g.co _
  have ml : L∈O := g.co _
  have h₁ : (k h)⁻¹*i*(A*L-A^2*(k h)⁻¹^2)∈O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem (as_member g.st) mi)
      (O.toSubring.sub_mem (O.toSubring.mul_mem ma ml)
        (O.toSubring.mul_mem (O.pow_mem ma 2) (O.pow_mem (as_member g.st) 2)))
  have eq : ((k h)⁻¹*i*(A*L-A^2*(k h)⁻¹^2) - (k h)⁻¹*i*V76 h)/2 = k h*(i*U h) := by
    have law := shear_law h
    change δ (W h)+realInclusion m.a*realInclusion m.b+W h^2 =
      A*L/k h^2-A^2/k h^4-2*U h at law
    have rel : S74 h = A*L/k h^2-A^2/k h^4-2*U h := by
      rw [S74,show q68 h = realInclusion m.a*realInclusion m.b from rfl]
      linear_combination law
    rw [V76,rel,inv_pow,←div_eq_mul_inv]
    field_simp
    ring_nf
    rw [inv_pow,← div_eq_mul_inv]
    field_simp <;> ring
  have two : (2:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using g.co ((2:ℂ)⁻¹)
  have ku := O.toSubring.mul_mem (O.toSubring.sub_mem h₁ mv) two
  rw [←div_eq_mul_inv,eq] at ku
  have t := smulW1f g.st ku
  rw [←mul_assoc,inv_mul_cancel₀ nk,one_mul] at t
  exact ⟨t,ku⟩

theorem consequenceW0k (g : ClockW0j h O η R) (bd : OrderW0k h O) :
    (V76 h/k h ∈ O ∨ V76 h/X h ∈ O) ∧
    Reduces O (U h/X h) 0 ∧ k h*(U h/X h)∈O ∧
    (X h/k h∈O → Reduces O (U h) 0 ∧ k h*U h∈O) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nx : X h≠0 := right_ne_zero_of_mul_eq_one g.one
  have hx : (k h)⁻¹*η*X h∈O := by rw [mul_assoc,g.one,mul_one];exact as_member g.st
  have rt := rateW0k g bd (as_member g.te) g.ne hx
  have he : U h/X h=η*U h := by rw [div_eq_inv_mul,←eq_inv_of_mul_eq_one_left g.one]
  rw [he]
  refine ⟨?_,rt.1,rt.2,?_⟩
  · rcases O.mem_or_inv_mem (X h/k h) with ok|ok
    · rw [div_eq_inv_mul] at ok
      left
      rw [div_eq_inv_mul]
      exact bd _ (inv_ne_zero nk) (by rw [inv_mul_cancel₀ nk];exact O.one_mem) ok
    · rw [inv_div,div_eq_inv_mul] at ok
      right
      rw [div_eq_inv_mul]
      exact bd _ (inv_ne_zero nx) ok (by rw [inv_mul_cancel₀ nx];exact O.one_mem)
  · intro i
    rw [div_eq_inv_mul] at i
    simpa only [one_mul] using rateW0k g bd O.one_mem one_ne_zero (by rw [mul_one];exact i)

end QSR.Integration.Ord.AxisField.Lower
