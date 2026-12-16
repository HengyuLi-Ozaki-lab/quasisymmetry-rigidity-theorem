import LowerSeries30

/-! The linear position term and its derivative both lie in L₁.
The quadratic term has weight one and its derivative has weight two. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LowerWeight
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1150000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

noncomputable def P := pos (domainParams h r) (q h r) (emptyPos 3)
noncomputable def cap (n : ℕ) := if n < 2 then 0 else 2
theorem cap_mono : Monotone cap := by
  intro i j le
  unfold cap
  split_ifs <;> omega

theorem two (a : Quad h r f) (i : ℕ) : VecW f 1 (P h r () 2 i) := by
  change VecW f 1 (posVec (q h r) () i)
  refine ⟨?_,?_,?_⟩
  · change f.W 1 (atY (q h r).t i ())
    unfold atY
    split
    · exact .of_mem (a.t _)
    · exact .of_mem (zero_mem _)
  · change f.W 1 (atY (q h r).u i ())
    unfold atY
    split
    · exact a.u _
    · exact .of_mem (zero_mem _)
  · change f.W 1 (vCoeff (q h r) i ())
    cases i with
    | zero => exact a.pure
    | succ i =>
      simp only [vCoeff,atY]
      split
      · exact a.v _
      · exact .of_mem (zero_mem _)

theorem one (cf : Coeff h r) (i : ℕ) : VecW f 0 (P h r () 1 i) := by
  match i with
  | 0 => exact ⟨.base (zero_mem _),.base (div_mem (one_mem _) cf.km),.base (mul_mem cf.km cf.jm)⟩
  | 1 => exact ⟨.base (zero_mem _),.base (zero_mem _),.base cf.km⟩
  | _+2 => exact VecW.zero

theorem position (cf : Coeff h r) (a : Quad h r f) :
    Tab f (fun n => min (n-1) 1) (restrict 3 (P h r ())) := by
  intro n i
  unfold restrict
  split
  · rename_i hi
    match n with
    | 0 => exact VecW.zero
    | 1 => exact one h r f cf i
    | 2 => exact two h r f a i
    | _+3 => omega
  · exact VecW.zero

noncomputable def diff (x : Vec K) : Vec K := (δ x.1,δ x.2.1,δ x.2.2)

theorem diff_one (cf : Coeff h r) (i : ℕ) : VecW f 0 (diff (P h r () 1 i)) := by
  have z : f.W 0 (δ 0) := by rw [map_zero]; exact .base (zero_mem _)
  match i with
  | 0 =>
    have dk : δ (1 / k h) ∈ L h 1 := by
      rw [deriv_div δ _ _ cf.hk,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
      exact div_mem (neg_mem cf.dk) (pow_mem cf.km _)
    have kj : δ (k h * j h) ∈ L h 1 := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (mul_mem cf.km cf.dj) (mul_mem cf.jm cf.dk)
    exact ⟨z,.base dk,.base kj⟩
  | 1 => exact ⟨z,z,.base cf.dk⟩
  | _+2 => exact ⟨z,z,z⟩

theorem diff_two (a : Quad h r f) (ds : f.W 1 (δ f.s)) (i : ℕ) :
    VecW f 2 (diff (P h r () 2 i)) := by
  obtain ⟨x,y,z⟩ := two h r f a i
  exact ⟨rate1 h f ds x,rate1 h f ds y,rate1 h f ds z⟩

theorem moving (cf : Coeff h r) {n : ℕ} (hn : n ≠ 0) {i w : ℕ}
    (v : VecW f w (P h r () n i)) (dv : VecW f w (diff (P h r () n i))) :
    VecW f w (arc (domainParams h r) (P h r) () n i) := by
  simp only [arc,if_neg hn]
  exact ⟨dv.1.sub (.left cf.km v.2.1),
    (dv.2.1.add (.left cf.km v.1)).sub (.left cf.tau v.2.2),
    dv.2.2.add (.left cf.tau v.2.1)⟩

theorem velocity (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s)) :
    Tab f cap (restrict 3 (arc (domainParams h r) (P h r) ())) := by
  intro n i
  unfold restrict
  split
  · rename_i hi
    match n with
    | 0 =>
      have hi' : i = 0 := by omega
      subst i
      exact ⟨.base (one_mem _),.base (zero_mem _),.base (zero_mem _)⟩
    | 1 => exact moving h r f cf (by decide : 1 ≠ 0) (one h r f cf i) (diff_one h r f cf i)
    | 2 =>
      exact moving h r f cf (by decide : 2 ≠ 0)
        ((two h r f a i).up (by decide : 1 ≤ 2)) (diff_two h r f a ds i)
    | _+3 => omega
  · exact VecW.zero

end QSR.Integration.Ord.AxisField.Third.LowerWeight
