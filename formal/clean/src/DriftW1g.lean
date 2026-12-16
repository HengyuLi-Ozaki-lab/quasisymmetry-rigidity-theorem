import BaseW1g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

theorem driftW1g (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (fin : FiniteOver (intrinsic h) (Positions h)) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (reg : LogW1e h O 1) :
    ¬ Reduces O (δ (W h)) 0 := by
  intro zero
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have hw := Reduces.self (⟨_,base _ mw⟩:O)
  have still := stillW1g h fin base st reg (by rw [one_mul]; exact zero)
  have s := boundedW0 h r rows co st (fun z hz => by simpa only [one_mul] using reg z hz)
    (fun z hz iz => by simpa only [one_mul] using still z hz iz) hw
  let c := -((mark.a:ℂ)*(mark.b:ℂ))
  have t := co.specialize c
  unfold c at t
  rw [map_neg (putConstant co),map_mul (putConstant co),←s.2] at t
  have l := (hw.pow 2).sub t
  rw [sub_self] at l
  have e : W h^2=algebraMap ℂ K c :=
    sub_eq_zero.mp (injectW1f base (sub_mem (pow_mem mw 2) ((FW1g h).algebraMap_mem c)) l)
  have d := congrArg δ e
  rw [Derivation.map_algebraMap,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at d
  have nw : W h≠0 := by intro e;rw [e] at tw;exact tw isAlgebraic_zero
  have dw : δ (W h)=0 := (mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_left two_ne_zero)).resolve_left nw
  obtain ⟨b,hb⟩ := (constant_iff (W h)).mp dw
  rw [hb] at tw
  exact tw (isAlgebraic_algebraMap b)

end QSR.Integration.Ord.AxisField.Lower
