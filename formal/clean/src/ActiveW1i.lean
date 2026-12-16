import PolarW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem multW1i (lg : LogW1e h O η) {z t : K} (mem : z ∈ intrinsic h)
    (hu : t*z ∈ O) (n : ℕ) : t*η^n*δ^[n] z ∈ O := by
  by_cases nz : z = 0
  · have zero : δ^[n] (0:K) = 0 := Function.iterate_fixed (map_zero δ) n
    rw [nz,zero,mul_zero]; exact O.zero_mem
  have q := O.toSubring.mul_mem hu (iterate69 (intrinsic_stable h) lg mem n)
  rwa [mul_assoc t z, mul_div_cancel₀ _ nz,← mul_assoc] at q

def ActiveW1i (O : ValuationSubring K) : Prop :=
  let η := (U h)⁻¹
  let γ := ((k h)⁻¹)^2*η
  LogW1e h O η ∧ Reduces O (η*δ (W h)) (-2) ∧ Reduces O (γ*V76 h) (-2) ∧
    ∃ H T Q, Reduces O (η*X h) H ∧ Reduces O (γ*η*δ (V76 h)) T ∧
    Reduces O (γ*η^2*δ (δ (V76 h))) Q ∧ T^2+4*H*T-2*Q=0

theorem activeW1i (r : Remaining) (rows : FieldRows h r)
    (fin : FiniteOver (intrinsic h) (Positions h))
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (pu : U h∉O) (hx : X h/U h∈O) : ActiveW1i h O := by
  let η := (U h)⁻¹
  let γ := ((k h)⁻¹)^2*η
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have hw := base _ mw
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nu : U h≠0 := by intro e;rw [e] at pu;exact pu O.zero_mem
  obtain ⟨c,one,_,s⟩:=pole_inverse pu
  have te : Reduces O η 0 := ⟨c,eq_inv_of_mul_eq_one_left one,s⟩
  rw [div_eq_inv_mul] at hx
  change η*X h∈O at hx
  have ho : η*U h=1 := inv_mul_cancel₀ nu
  have lg := logBoundW1i h base st (as_member te) hx (by rw [ho];exact O.one_mem) fin
  have tw : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have a := (smulW1f te (shearIW1i h base st)).sub tw
  rw [mul_add,mul_left_comm η (2:K),ho,mul_one,add_sub_cancel_right,zero_sub] at a
  have mq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have mz : Reduces O (γ*V76 h) (-2) := by
    have e := (smulW1f te (O.toSubring.add_mem mq (O.pow_mem hw 2))).add a
    rw [zero_add,←mul_add] at e
    rw [V76,show γ*(k h^2*S74 h)=η*S74 h by dsimp [γ];field_simp <;> ring]
    exact e
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have jet := multW1i h lg (low (first_coords h).2.2.2) hx
  have d : η^2*δ (X h)∈O := by simpa only [pow_one,←sq] using jet 1
  have f : η^3*δ (δ (X h))∈O := by simpa only [show η*η^2=η^3 by ring] using jet 2
  have v := multW1i h lg vmemW1i (as_member mz)
  have t : γ*η*δ (V76 h) ∈ O := by simpa only [pow_one] using v 1
  have q : γ*η^2*δ (δ (V76 h)) ∈ O := v 2
  have mh := Reduces.self (⟨_,hx⟩:O)
  have mt := Reduces.self (⟨_,t⟩:O)
  have mQ := Reduces.self (⟨_,q⟩:O)
  exact ⟨lg,a,mz,_,_,_,mh,mt,mQ,polarW1i h r rows co st hw te (as_member a) mz mh
    (Reduces.self (⟨_,d⟩:O)) (Reduces.self (⟨_,f⟩:O)) mt mQ⟩

end QSR.Integration.Ord.AxisField.Lower
