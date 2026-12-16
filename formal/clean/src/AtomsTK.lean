import RateTK
import SliceTK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTK
open FaceZ





variable {η : K} {R Z T : ResidueField O}
theorem atoms (r : Remaining) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (X h/k h) Z)
    (rt : Reduces O ((k h)⁻¹*torque h) T) :
    ∀ i, Read O η (X h/k h) (orders i) (readW0q h r (source i)) (lifts (putConstant g.co (m.a:ℂ)) (putConstant g.co (m.b:ℂ)) (putConstant g.co (m.lam:ℂ)) (putConstant g.co (r.K₀:ℂ)) (putConstant g.co (r.p₂ 0:ℂ)) (putConstant g.co (r.p₂ 1:ℂ)) (putConstant g.co (r.p₂ 2:ℂ)) (putConstant g.co (r.m₂ 0:ℂ)) (putConstant g.co (r.m₂ 2:ℂ)) (putConstant g.co (r.f₃ 0:ℂ)) (putConstant g.co (r.f₃ 2:ℂ)) R Z T i) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have eq : η*(X h/k h)=(k h)⁻¹ := by rw [←mul_div_assoc,g.one,one_div]
  have mx : X h∈intrinsic h :=
    (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i))
      (first_coords h).2.2.2
  have re : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  have x0 : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨x1,x2,x3,x4,x5⟩ := five g g.me g.ne mx re x0
  obtain ⟨t1,t2,t3,t4,t5⟩ := five (γ:=(k h)⁻¹) (L:=torque h) g (inv_mem (intrinsic_jets h 0).1)
    (inv_ne_zero nk) (torsion_mem h) (CommonTA.logK g) rt
  intro i
  by_cases hi : i < 25
  · interval_cases i
    · intro _
      change Reduces O (η^1*(X h/k h)^1*k h) (((1:ℕ):ResidueField O))
      rw [pow_one,pow_one,eq,inv_mul_cancel₀ nk,Nat.cast_one]
      exact Reduces.one O
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (m.a:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (m.b:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (m.lam:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.K₀:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.p₂ 0:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.p₂ 1:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.p₂ 2:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.m₂ 0:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.m₂ 2:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.f₃ 0:ℂ))
    · exact Read.base (s:=η) (t:=X h/k h) (g.co.specialize (r.f₃ 2:ℂ))
    · intro _
      change Reduces O (η^1*(X h/k h)^0*W h) (-((1:ℕ):ResidueField O)*R)
      rw [pow_one,pow_zero,mul_one,Nat.cast_one,neg_mul,one_mul]
      exact rw
    · intro _
      change Reduces O (η^1*(X h/k h)^0*(X h)) ((1:ℕ):ResidueField O)
      rw [pow_zero,mul_one]
      convert x0 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^2*(X h/k h)^0*(δ (X h))) R
      rw [pow_zero,mul_one]
      convert x1 using 1 <;> ring
    · intro _
      change Reduces O (η^3*(X h/k h)^0*(δ (δ (X h)))) (((2:ℕ):ResidueField O)*(R^2))
      rw [pow_zero,mul_one]
      convert x2 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^4*(X h/k h)^0*(δ (δ (δ (X h))))) (((6:ℕ):ResidueField O)*(R^3))
      rw [pow_zero,mul_one]
      convert x3 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^5*(X h/k h)^0*(δ (δ (δ (δ (X h)))))) (((24:ℕ):ResidueField O)*(R^4))
      rw [pow_zero,mul_one]
      convert x4 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^6*(X h/k h)^0*(δ (δ (δ (δ (δ (X h))))))) (((120:ℕ):ResidueField O)*(R^5))
      rw [pow_zero,mul_one]
      convert x5 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^1*(X h/k h)^1*(torque h)) T
      rw [pow_one]
      have t0 := rt
      rw [←eq] at t0
      rw [pow_one];exact t0
    · intro _
      change Reduces O (η^2*(X h/k h)^1*(δ (torque h))) T
      rw [pow_one]
      rw [←eq] at t1
      convert t1 using 1 <;> ring
    · intro _
      change Reduces O (η^3*(X h/k h)^1*(δ (δ (torque h)))) (T*(((1:ℕ):ResidueField O)+R))
      rw [pow_one]
      rw [←eq] at t2
      convert t2 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^4*(X h/k h)^1*(δ (δ (δ (torque h))))) (T*((((1:ℕ):ResidueField O)+R)*(((1:ℕ):ResidueField O)+(((2:ℕ):ResidueField O)*R))))
      rw [pow_one]
      rw [←eq] at t3
      convert t3 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^5*(X h/k h)^1*(δ (δ (δ (δ (torque h)))))) ((T*(((1:ℕ):ResidueField O)+R))*((((1:ℕ):ResidueField O)+(((2:ℕ):ResidueField O)*R))*(((1:ℕ):ResidueField O)+(((3:ℕ):ResidueField O)*R))))
      rw [pow_one]
      rw [←eq] at t4
      convert t4 using 1 <;> push_cast <;> ring
    · intro _
      change Reduces O (η^6*(X h/k h)^1*(δ (δ (δ (δ (δ (torque h))))))) ((T*(((1:ℕ):ResidueField O)+R))*((((1:ℕ):ResidueField O)+(((2:ℕ):ResidueField O)*R))*((((1:ℕ):ResidueField O)+(((3:ℕ):ResidueField O)*R))*(((1:ℕ):ResidueField O)+(((4:ℕ):ResidueField O)*R)))))
      rw [pow_one]
      rw [←eq] at t5
      convert t5 using 1 <;> push_cast <;> ring
  have ne (j : ℕ) (hj : j < 25) : i≠j := by omega
  simp only [orders,source,lifts,entry,if_neg (ne 0 (by decide)),if_neg (ne 1 (by decide)),if_neg (ne 2 (by decide)),if_neg (ne 3 (by decide)),if_neg (ne 4 (by decide)),if_neg (ne 5 (by decide)),if_neg (ne 6 (by decide)),if_neg (ne 7 (by decide)),if_neg (ne 8 (by decide)),if_neg (ne 9 (by decide)),if_neg (ne 10 (by decide)),if_neg (ne 11 (by decide)),if_neg (ne 12 (by decide)),if_neg (ne 13 (by decide)),if_neg (ne 14 (by decide)),if_neg (ne 15 (by decide)),if_neg (ne 16 (by decide)),if_neg (ne 17 (by decide)),if_neg (ne 18 (by decide)),if_neg (ne 19 (by decide)),if_neg (ne 20 (by decide)),if_neg (ne 21 (by decide)),if_neg (ne 22 (by decide)),if_neg (ne 23 (by decide)),if_neg (ne 24 (by decide))]
  intro _
  change Reduces O (η^0*(X h/k h)^1*((1:ℕ):K)) Z
  rw [pow_zero,pow_one,one_mul,Nat.cast_one,mul_one]
  exact rz

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
