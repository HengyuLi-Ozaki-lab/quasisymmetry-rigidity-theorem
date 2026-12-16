import WeightW4m
import ClosedW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

theorem grouped (na : A≠0) (nd : d≠0) (hx : x/(A*d)∈R) : Fil R A d 1 1 x :=
  ⟨_,hx,by rw [pow_one,pow_one,mul_div_cancel₀ _ (mul_ne_zero na nd)]⟩

theorem before (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ) :
    Marks (scaledRing σ) (σ 9) (σ 10) (fun j => (raw j).eval σ) outside := by
  have nd := (unitD sys).1
  have a := adjusted (c.gv.nonzero (neg_ne_zero.mpr one_ne_zero))
  refine ⟨gen σ 0,gen σ 2,?_⟩
  intro j h
  by_cases g : j=9
  · subst j;exact ⟨1,(scaledRing σ).one_mem,by change σ 9=(σ 9)^1*(σ 10)^0*1;simp⟩
  by_cases u : j=10
  · subst j;exact ⟨1,(scaledRing σ).one_mem,by change σ 10=(σ 9)^0*(σ 10)^1*1;simp⟩
  by_cases l : 34≤j ∧ j≤36
  · obtain ⟨lb,ub⟩ := l
    interval_cases j
    · exact grouped c.ng nd a.1
    · exact grouped c.ng nd a.2.1
    · exact grouped c.ng nd a.2.2
  simp only [outside,if_neg g,if_neg u,if_neg l,decide_eq_true_eq] at h ⊢
  rw [raw,if_neg (show j≠34 by omega),if_neg (show j≠35 by omega),if_neg (show j≠36 by omega)]
  exact plain (scaledSlots c fr sys j h)

theorem afterMap (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ) :
    Marks (scaledRing σ) (σ 9) (σ 10) (chart σ) localTag := by
  have nd := (unitD sys).1
  refine ⟨gen σ 0,gen σ 2,?_⟩
  intro j h
  by_cases g : j=9
  · subst j;exact ⟨1,(scaledRing σ).one_mem,by change σ 9=(σ 9)^1*(σ 10)^0*1;simp⟩
  by_cases u : j=10
  · subst j;exact ⟨1,(scaledRing σ).one_mem,by change σ 10=(σ 9)^0*(σ 10)^1*1;simp⟩
  by_cases l : j=12 ∨ j=14 ∨ j=15
  · rcases l with rfl|rfl|rfl
    · exact grouped c.ng nd (x:=xi.eval σ) (gen σ 6)
    · exact grouped c.ng nd (x:=zc.eval σ) (gen σ 7)
    · exact grouped c.ng nd (x:=pc.eval σ) (gen σ 8)
  simp only [localTag,if_neg g,if_neg u,if_neg l,decide_eq_true_eq] at h ⊢
  apply plain
  by_cases t : j=13
  · subst j;rw [chartE];exact gen σ 1
  by_cases i : j=1
  · subst j;exact intCast_mem (scaledRing σ) 1
  rw [chart,Face4h.back,if_neg i,if_neg (show j≠12 by omega),if_neg t,
    if_neg (show j≠14 by omega),if_neg (show j≠15 by omega)]
  exact scaledSlots c fr sys j (Or.inl (by omega))

theorem Marks.member (h : Marks R A d τ localTag) (i : ℕ) (p : i<16) : τ i∈R := by
  have ok : (localTag i).2.2=true := by unfold localTag;split_ifs <;> simp [p]
  obtain ⟨u,m,eq⟩ := h.atom i ok
  rw [eq]
  exact R.mul_mem (R.mul_mem (R.pow_mem h.ma _) (R.pow_mem h.dd _)) m

theorem filterClosed (s₀ : Table O M r σ R) (eq : Rates σ r)
    (cl : ∀ z∈R, r*δ z∈R) (m : Fil R (σ 9) (σ 10) 3 2 x) :
    Fil R (σ 9) (σ 10) 3 2 (r*δ x) := by
  obtain ⟨u,mu,rfl⟩ := m
  refine ⟨r*δ u - (2+base σ*calm σ)*u, R.sub_mem (cl u mu)
    (R.mul_mem (R.add_mem (by exact_mod_cast natCast_mem R 2) (R.mul_mem s₀.me s₀.mc)) mu), ?_⟩
  simp only [pow_succ,pow_zero,one_mul,Derivation.leibniz,smul_eq_mul]
  linear_combination 3 * σ 9^2 * σ 10^2 * u * eq.a + 2 * σ 9^3 * σ 10 * u * eq.d

end Face4m
end QSR.Integration.Ord.AxisField.Lower
