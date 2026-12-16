import Cut41

/-! Residues kept before taking any valuation. The symbols D1, R2, E2, P3
are the coefficients of m, m², m², m³, respectively. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

noncomputable def D1 (u v : F) := 4*f.N*u*(f.z-f.N/f.z)+8*ii F*f.N*u+v*(f.N/f.z-f.z)
noncomputable def R2 (u v : F) := 4*u*(f.N/f.z)-16*ii F*u-v/f.z
noncomputable def E2 (u v a : F) :=
  (3*f.N*u-v/2)*f.z + (-f.N*u+v/2)*(f.N/f.z) + f.N*(5*a*j/2+4*ii F*u)
noncomputable def P3 (u : F) := -4*ii F*f.N*u
noncomputable def dE2 (u v : F) :=
  (3*f.N*u-v/2)*f.z - (-f.N*u+v/2)*(f.N/f.z)

theorem final_coefficient (u v : F) :
    f.N^3*(f.dE2 u v - f.P3 u - f.N*f.R2 u v - f.D1 u v/2) = f.verticalC u := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  unfold D1 R2 dE2 P3 verticalC
  simp only [div_eq_mul_inv]
  ring

theorem Cut.unpack {f : Fiber d k j} {n : ℕ} {x : F} (h : f.Cut n x) :
    ∃ a b c : F, f.W n a ∧ f.W n b ∧ f.W (n-1) c ∧ x=a+f.s*b+f.ell*c := by
  induction h with
  | @low n x h =>
    exact ⟨x,0,0,h,W.of_mem (zero_mem _),W.of_mem (zero_mem _),by ring⟩
  | @slope n x h =>
    exact ⟨0,x,0,W.of_mem (zero_mem _),h,W.of_mem (zero_mem _),by ring⟩
  | @angle n x h =>
    exact ⟨0,0,x,W.of_mem (zero_mem _),W.of_mem (zero_mem _),h,by ring⟩
  | add _ _ ih ig =>
    obtain ⟨a,b,c,wa,wb,wc,rfl⟩ := ih
    obtain ⟨p,q,r,wp,wq,wr,rfl⟩ := ig
    exact ⟨a+p,b+q,c+r,wa.add wp,wb.add wq,wc.add wr,by ring⟩

end QSR.Integration.Ord.AxisField.Fiber
