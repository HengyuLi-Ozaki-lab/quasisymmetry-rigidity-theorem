import TailW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {x y z D : ResidueField O} {γ v : K}

def EndsW1k (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    U h∉O → Reduces O (k h^4/U h) 0 ∧ Reduces O (X h/U h) 0 ∧
      Reduces O ((U h)⁻¹*δ (inc (torsion h))/inc (torsion h)) 0 ∧
      Reduces O (δ ((U h)⁻¹)) 0 ∧ Reduces O ((U h)⁻¹*δ (W h)) (-2)

theorem endsW1k (r : Remaining) (rows : FieldRows h r) (prev : EndsW1j h) :
    EndsW1k h := by
  intro O base st pu
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have nu : U h≠0 := by intro e;rw [e] at pu; exact pu O.zero_mem
  obtain ⟨c,one,_,s⟩ := pole_inverse pu
  let η := (U h)⁻¹
  have te : Reduces O η 0 := ⟨c,eq_inv_of_mul_eq_one_left one,s⟩
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have me : η∈intrinsic h := inv_mem (low (first_coords h).2.2.1)
  have act : ActiveW1i h O := by
    rcases prev O base st with t|t|t
    · exact False.elim (pu t.1)
    · exact t.2.2
    · exact False.elim (pu (as_member t.2.1))
  obtain ⟨lg,dw,vz,x,T,Q,hx,ht,hq,pol⟩ := act
  let y := -T/2
  have ty : T= -2*y := by unfold y; ring
  rw [ty] at ht pol
  have qy : Q= -4*x*y+2*y^2 := by linear_combination -pol/2
  rw [qy] at hq
  obtain ⟨x0,y0,e0⟩ := tailW1k r rows co lg me (inv_ne_zero nu) st te (base _ mw) dw hx vz ht hq
  obtain ⟨d,dd⟩ := logW1k co lg me (inv_ne_zero nu) hx vz ht
  rw [y0,neg_zero] at d
  rw [x0,mul_zero,y0,sub_zero] at dd
  rw [x0] at hx
  rw [div_eq_inv_mul (X h)]
  refine ⟨?_,hx,driftW1k nu d,dd,dw⟩
  rw [div_eq_inv_mul (k h^4)]
  rwa [inv_pow,div_inv_eq_mul] at e0

end QSR.Integration.Ord.AxisField.Lower
