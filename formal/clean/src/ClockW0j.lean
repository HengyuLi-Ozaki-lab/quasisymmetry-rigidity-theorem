import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

structure ClockW0j (O : ValuationSubring K) (η : K) (R : ResidueField O) : Prop where
  co : ConstantsIn O
  st : Reduces O (k h)⁻¹ 0
  te : Reduces O η 0
  ne : η≠0
  me : η∈intrinsic h
  one : η*X h=1
  log : LogW1e h O η
  still : Still75 h O η
  de : Reduces O (δ η) (-R)
  pos : PosIW1i R
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t, Reduces O (η*δ z/z) t → PosIW1i (-t)

structure MovingW0j (O : ValuationSubring K) (η : K) (R : ResidueField O) : Prop
    extends ClockW0j h O η R where
  iw : W h∈O

theorem motionW0j (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (co : ConstantsIn O) (out : k h∉O) (bad : X h∉O) :
    ∃ R, ClockW0j h O (X h)⁻¹ R := by
  let η := (X h)⁻¹
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨t,e,_,small⟩ := pole_inverse out
  have st : Reduces O (k h)⁻¹ 0 := ⟨t,eq_inv_of_mul_eq_one_left e,small⟩
  obtain ⟨a,one,_,s⟩ := pole_inverse bad
  have te : Reduces O η 0 := ⟨a,eq_inv_of_mul_eq_one_left one,s⟩
  have nx : X h≠0 := by intro e;rw [e] at bad;exact bad O.zero_mem
  have ne : η≠0 := inv_ne_zero nx
  have p : η*X h=1 := inv_mul_cancel₀ nx
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have me : η∈intrinsic h := inv_mem (low (first_coords h).2.2.2)
  have gen := l2.trans f.second_tuple_layer
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  obtain ⟨lg,all⟩ := pole_clockW0 gen rank co mk out
    (show η*δ (k h)/k h ∈ O by rw [mul_div_assoc];exact p.symm ▸ O.one_mem)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have fin := pole_finiteW0 gen rank co mk out
  have inc (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (η * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [q,p]
    exact (Reduces.one O).neg
  have sl (z : K) (hz : z∈intrinsic h) (nz : z≠0) (sz : Reduces O z 0)
      (t : ResidueField O) (rt : Reduces O (η*δ z/z) t) : PosIW1i (-t) :=
    posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc (inv_ne_zero nk) st rfl
      de lg all dt hz nz sz rt)
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (η*δ η/η) v := ⟨_,Reduces.self (⟨_,lg _ me⟩:O)⟩
  refine ⟨-v,co,st,te,ne,me,p,lg,all,?_,sl _ me ne te v rv,sl⟩
  rw [mul_div_cancel_left₀ _ ne] at rv
  rwa [neg_neg]

variable {h} {R : ResidueField O}

theorem MovingW0j.dw (g : MovingW0j h O η R) : Reduces O (η*δ (W h)) 0 := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact g.still _ (low (first_coords h).2.1) g.iw

end QSR.Integration.Ord.AxisField.Lower
