import FiberPhysical

/-! Assemble the seven complex generators from the true marked axis.
The radial reduction is used even if the ordinary locus is disconnected. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem make_fiber {r : Remaining} (h : Ready u m) (idn : Identification m r A)
    (ord : ∃ s, Pivot.Ordinary m s) {p q : R}
    (hp : ∀ s, p.val s = ↑(A.p (low m s))) (hq : ∀ s, q.val s = ↑(A.q (low m s))) :
    ∃ f : Fiber δ (inc (curvature h)) (inc (shear h)), f.p = inc p ∧ f.q = inc q := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let k := inc (curvature h)
  let j := inc (shear h)
  let α := algebraMap ℂ K (A.a:ℂ)⁻¹
  let b := algebraMap ℂ K (A.b:ℂ)
  have ha : A.a ≠ 0 := idn.a.symm ▸ m.a_ne
  have nz : α ≠ 0 :=
    (map_ne_zero _).mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
  have nk : k ≠ 0 := inc_ne (curvature_nonzero h)
  have tk := pair_mem δ k j (le_refl 0)
  have mk : k ∈ L h 0 := tk.1
  have mj : j ∈ L h 0 := tk.2
  have ma : α ∈ L h 0 := (L h 0).algebraMap_mem _
  have mb : b ∈ L h 0 := (L h 0).algebraMap_mem _
  have two : (2:K) ∈ L h 0 := by exact_mod_cast (L h 0).natCast_mem 2
  have four : (4:K) ∈ L h 0 := by exact_mod_cast (L h 0).natCast_mem 4
  have mk4 := mul_mem two (pow_mem mk 4)
  have mB := mul_mem mk4 ma
  have hor := congrArg inc (fiber_horizontal h ha hp)
  have ver := congrArg inc (fiber_vertical h ha hq)
  simp only [map_sub,map_add,map_mul,map_neg,map_pow,inc.commutes,map_ofNat,← δ_inc] at hor ver
  refine ⟨⟨inc p,inc q,4*k*α,2*k^4*α,-(4*k^2*j),2*k^4*α*b+2*k^4*j^2-2,
    mul_mem (mul_mem four mk) ma,mB,neg_mem (mul_mem (mul_mem four (pow_mem mk 2)) mj),
    sub_mem (add_mem (mul_mem mB mb) (mul_mem mk4 (pow_mem mj 2))) two,
    mul_ne_zero (mul_ne_zero (by norm_num) nk) nz,
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 nk)) nz,
    ?_,(div_eq_iff two_ne_zero).mpr hor,ver,fiber_regular h idn ord hp hq⟩,rfl,rfl⟩
  change 4*k*α*(k^3*inc p/2) = 2*k^4*α*inc p
  ring

theorem fiber (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    (ord : ∃ s, Pivot.Ordinary m s) :
    ∃ (f : Fiber δ (inc (curvature h)) (inc (shear h))) (p q : R),
      f.p = inc p ∧ f.q = inc q ∧
      (∀ s, p.val s = (Pivot.P m s : ℂ)) ∧ (∀ s, q.val s = (Pivot.Q m s : ℂ)) ∧
      f.N ≠ 0 ∧ f.z ≠ 0 ∧ L h 1 = IntermediateField.adjoin ℂ f.first ∧
      L h 2 = IntermediateField.adjoin ℂ f.second ∧ δ f.s ∈ L h 2 ∧
      L h 3 = IntermediateField.adjoin ℂ f.third ∧ intrinsic h = IntermediateField.adjoin ℂ f.third := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A := Lead.system m.a m.b m.lam r
  have idn : Identification m r A := Lead.identify h r
  have ha : A.a ≠ 0 := idn.a.symm ▸ m.a_ne
  obtain ⟨⟨p,_,pe⟩,⟨q,_,qe⟩,_⟩ := leading (A:=A) h ha
  obtain ⟨f,hp,hq⟩ := make_fiber h idn ord pe qe
  obtain ⟨a,ha₂,ae⟩ := first_mem h r
  have eq := row_transfer h 3 pe qe ae (fun s => (Lead.necessary h rows s).1)
  have row : f.p*δ^[3] (inc (curvature h)) + f.q*δ^[3] (inc (shear h)) ∈ L h 2 := by
    rw [hp,hq,eq_neg_of_add_eq_zero_left eq]
    exact neg_mem ha₂
  refine ⟨f,p,q,hp,hq,?_,?_,f.N_ne,f.z_ne,f.first_eq,f.second_eq,f.radial row,
    f.third_eq row,(seven h rows ord).1.trans (f.third_eq row)⟩
  · intro s
    exact (pe s).trans (congrArg Complex.ofReal (symbols h idn s).1)
  · intro s
    exact (qe s).trans (congrArg Complex.ofReal (symbols h idn s).2.1)

end QSR.Integration.Ord.AxisField
