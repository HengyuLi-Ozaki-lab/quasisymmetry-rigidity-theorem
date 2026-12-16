import ActualAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

theorem Physical.motion (a : Physical h s O r σ) (g : Tangent69 h O (X h)⁻¹)
    (mz : z2g h s ∈ intrinsic h) :
    Motion h O (X h)⁻¹ (liftJet h s σ) := by
  let η := (X h)⁻¹
  let τ := liftJet h s σ
  let S := algebraMap ℂ K s
  let T := η*k h^2
  let z := z2g h s
  let N := centre h s
  have l := a.law
  have motion := l.calculus
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mp : P h∈intrinsic h := mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : N∈intrinsic h := add_mem mp
    (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have mt : T∈intrinsic h := mul_mem g.inside (pow_mem (intrinsic_jets h 0).1 2)
  have ms : S∈intrinsic h := (intrinsic h).algebraMap_mem s
  have mi : z⁻¹∈intrinsic h := inv_mem mz
  have m2 : (2:K)∈intrinsic h := ofNat_mem _ 2
  have m4 : (4:K)∈intrinsic h := ofNat_mem _ 4
  have me : S*T*z⁻¹/4∈intrinsic h := div_mem (mul_mem (mul_mem ms mt) mi) m4
  have md : ∀ x, x∈intrinsic h → D η x∈intrinsic h :=
    fun x hx => mul_mem g.inside (intrinsic_stable h _ hx)
  refine ⟨?_,motion.1,motion.2,?_⟩
  · intro j hj
    interval_cases j
    · change σ 0∈intrinsic h
      rw [a.id₀];exact (intrinsic h).algebraMap_mem _
    · change σ 1∈intrinsic h
      rw [a.old.w];exact lo (first_coords h).2.1
    · change σ 2∈intrinsic h
      rw [a.old.a];exact (intrinsic h).algebraMap_mem _
    · change σ 3∈intrinsic h
      rw [a.old.b];exact (intrinsic h).algebraMap_mem _
    · change σ 4∈intrinsic h
      rw [a.old.lam];exact (intrinsic h).algebraMap_mem _
    · change σ 5∈intrinsic h
      rw [a.old.c5];exact (intrinsic h).algebraMap_mem _
    · change σ 6∈intrinsic h
      rw [a.old.c6];exact (intrinsic h).algebraMap_mem _
    · change σ 7∈intrinsic h
      rw [a.old.c7];exact (intrinsic h).algebraMap_mem _
    · change σ 8∈intrinsic h
      rw [a.old.c8];exact (intrinsic h).algebraMap_mem _
    · exact div_mem (mul_mem g.inside mz) (mul_mem ms mt)
    · exact add_mem mp m2
    · exact sub_mem (md _ mp) (mul_mem m2 (add_mem mp m2))
    · exact sub_mem me mn
    · exact div_mem mi m4
    · change σ 14∈intrinsic h
      rw [a.old.t];exact mt
  · exact sub_mem (mul_mem (sub_mem m2 mn) me) (md _ mn)

end QSR.Integration.Ord.AxisField.Lower.OriginAS
