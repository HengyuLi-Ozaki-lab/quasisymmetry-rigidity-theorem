import Leading0ab
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Faint0ab
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r TraceGa FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {R b p : ResidueField O}

structure Place (h : Ready u m) (O : ValuationSubring K) (η : K) (ν : ℚ) : Prop where
  co : ConstantsIn O
  hk : Reduces O (k h) 0
  me : η∈intrinsic h
  ne : η≠0
  te : Reduces O η 0
  se : Reduces O (η*(k h)⁻¹^2) 0
  de : Reduces O (δ η) (-1)
  lg : LogW1e h O η
  still : Still75 h O η
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t, Reduces O (η*δ z/z) t → PosIW1i (-t)
  hw : Reduces O (η*W h) (-1)
  hx : Reduces O (η*X h) (-ν)
  pos : 0<ν
  lt : ν<1/2
  pole : δ (k h^2)∉O

theorem adapted (g : Local h O e (1+2*p) (-(1+2*p)) p) :
    ∃ ν, Place h O (-(W h)⁻¹) ν := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,hv,rfl⟩ := g.pk
  have hp : 0<1+2*v := by positivity
  have nz : ((1+2*v:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr hp.ne'
  push_cast at nz
  have nw : W h≠0 := fun z => g.out (z.symm ▸ O.zero_mem)
  have ne := g.ne
  let η := -(W h)⁻¹
  let c := η/e
  have cv : Reduces O c ((1+2*(v:ResidueField O))⁻¹) := by
    have i := (Reduces.one O).div g.hw (neg_ne_zero.mpr nz)
    rw [one_div,one_div,inv_neg] at i
    have j := i.neg
    rw [neg_neg] at j
    convert j using 1
    unfold c η
    rw [div_eq_mul_inv,neg_mul,mul_inv_rev]
  have mw : W h∈intrinsic h := by
    have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact low (first_coords h).2.1
  have te : Reduces O η 0 := by
    have f := smulW1f g.te (as_member cv)
    rwa [show e*c=η by unfold c;rw [mul_div_cancel₀ _ ne]] at f
  have de : Reduces O (δ η) (-1) := by
    have v' := g.slope.div g.hw (neg_ne_zero.mpr nz)
    rw [div_neg,div_self nz] at v'
    convert v' using 1
    unfold η
    rw [map_neg,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  have se := g.ss.neg
  rw [neg_zero,←neg_mul] at se
  refine ⟨v/(1+2*v),g.co,g.hk,neg_mem (inv_mem mw),neg_ne_zero.mpr (inv_ne_zero nw),
    te,se,de,?_,?_,?_,?_,?_,div_pos hv hp,?_,velocity_pole g⟩
  · intro z mz
    have f := O.toSubring.mul_mem (as_member cv) (g.lg _ mz)
    change c*(e*δ z/z)∈O at f
    rwa [← mul_div_assoc,←mul_assoc,show c*e=η from div_mul_cancel₀ _ ne] at f
  · intro z mz iz
    have f := smulW1f (g.still _ mz iz) (as_member cv)
    rw [mul_comm _ c,←mul_assoc,show c*e=η from div_mul_cancel₀ _ ne] at f
    exact f
  · intro z mz sz iz t ht
    obtain ⟨j,hj⟩ : ∃ j, Reduces O (e*δ z/z) j := ⟨_,Reduces.self (⟨_,g.lg _ mz⟩:O)⟩
    obtain ⟨q,hq,eq⟩ := g.strict _ mz sz iz j hj
    have f := cv.mul hj
    rw [← mul_div_assoc,←mul_assoc,show c*e=η from div_mul_cancel₀ _ ne] at f
    refine ⟨q/(1+2*v),div_pos hq hp,?_⟩
    rw [ht.unique f,←mul_neg,eq]
    push_cast
    ring
  · rw [neg_mul,inv_mul_cancel₀ nw]
    exact (Reduces.one O).neg
  · have f := cv.mul g.hx
    rw [←mul_assoc,show c*e=η from div_mul_cancel₀ _ ne] at f
    convert f using 1
    push_cast
    ring
  · rw [div_lt_div_iff₀ hp (by norm_num : (0:ℚ)<2)]
    linarith

theorem weak {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : Reduces O (k h) 0) :
    ∃ ν, Place h O (-(W h)⁻¹) ν := by
  obtain ⟨_,v⟩ := weak_clock gen rank r rows co out ik
  exact adapted v

end QSR.Integration.Ord.AxisField.Lower.Faint0ab
