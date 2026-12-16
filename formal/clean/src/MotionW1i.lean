import LogW1i
import PosW1i
import StrictW1i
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

structure MovingW1i (O : ValuationSubring K) (η : K) (R : ResidueField O) : Prop where
  base : ∀ z ∈ FW1g h, z∈O
  st : Reduces O (k h)⁻¹ 0
  te : Reduces O η 0
  ne : η≠0
  me : η∈intrinsic h
  one : η*X h=1
  log : LogW1e h O η
  still : Still75 h O η
  dw : Reduces O (η*δ (W h)) 0
  de : Reduces O (δ η) (-R)
  pos : PosIW1i R
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t, Reduces O (η*δ z/z) t → PosIW1i (-t)

theorem movingW1i (fin : FiniteOver (intrinsic h) (Positions h))
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (bad : X h∉O) (su : Reduces O (U h/X h) 0) :
    ∃ R, MovingW1i h O (X h)⁻¹ R := by
  let η := (X h)⁻¹
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨e,one,_,s⟩ := pole_inverse bad
  have te : Reduces O η 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have nx : X h≠0 := by intro e;rw [e] at bad;exact bad O.zero_mem
  have ne : η≠0 := inv_ne_zero nx
  have p : η*X h=1 := inv_mul_cancel₀ nx
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have me : η∈intrinsic h := inv_mem (low (first_coords h).2.2.2)
  rw [div_eq_mul_inv,mul_comm] at su
  have lg := logBoundW1i h base st (as_member te) (by rw [p];exact O.one_mem) (as_member su) fin
  have dw := baseW1i h base st te su
  have all := stillW1g h fin base st lg dw
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [q,p]
    exact (Reduces.one O).neg
  have sl (z : K) (hz : z∈intrinsic h) (nz : z≠0) (sz : Reduces O z 0)
      (t : ResidueField O) (rt : Reduces O (η*δ z/z) t) : PosIW1i (-t) :=
    posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 base (inv_ne_zero nk) st (baseW1g h)
      (baseStillW1g h base dw) lg all dt hz nz sz rt)
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (η*δ η/η) v := ⟨_,Reduces.self (⟨_,lg _ me⟩:O)⟩
  refine ⟨-v,base,st,te,ne,me,p,lg,all,dw,?_,sl _ me ne te v rv,sl⟩
  rw [mul_div_cancel_left₀ _ ne] at rv
  rwa [neg_neg]

variable {h} {R Y : ResidueField O}
theorem positiveW1i (g : MovingW1i h O η R) {γ : K} (mg : γ∈intrinsic h)
    (ng : γ≠0) (dg : Reduces O (η*δ γ/γ) (-Y)) (sm : Reduces O (γ*k h) 0) :
    PosIW1i (Y-1) := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ok : η*δ (γ*k h)/(γ*k h)=η*δ γ/γ+η*X h := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,X]
    field_simp
    ring
  have q : Reduces O (η*δ (γ*k h)/(γ*k h)) (-Y+1) := by
    rw [ok,g.one];exact dg.add (Reduces.one O)
  have e := g.strict _ (mul_mem mg mk) (mul_ne_zero ng nk) sm _ q
  rwa [show -(-Y+1)=Y-1 by ring] at e

end QSR.Integration.Ord.AxisField.Lower
