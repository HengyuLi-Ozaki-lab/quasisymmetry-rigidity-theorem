import JetW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

variable {T : K}

theorem Err.sub (a : Err R T E x) (c : Err R T E y) : Err R T E (x-y) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := a
  obtain ⟨w,hw,l,hl,rfl⟩ := c
  exact ⟨_,R.sub_mem hu hw,_,R.sub_mem hv hl,by ring⟩

theorem Err.mul (a : Err R T E x) (c : y∈R) : Err R T E (y*x) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := a
  exact ⟨_,R.mul_mem c hu,_,R.mul_mem c hv,by ring⟩

noncomputable def carry (a c : Five) : Form65 :=
  (.add (.add (.mul (a 1) (c 4)) (.add (.mul (a 2) (c 3)) (.add (.mul (a 3) (c 2)) (.mul (a 4) (c 1))))) (.mul vv (.add (.add (.mul (a 2) (c 4)) (.add (.mul (a 3) (c 3)) (.mul (a 4) (c 2)))) (.mul vv (.add (.add (.mul (a 3) (c 4)) (.mul (a 4) (c 3))) (.mul vv (.mul (a 4) (c 4))))))))

theorem mul5 (τ : ℕ → K) (a c : Five) :
    (polynomial (convolution a c)).eval τ =
      (polynomial a).eval τ * (polynomial c).eval τ - (τ 13)^5*(carry a c).eval τ := by
  simp only [polynomial,convolution,pack5,carry,vv,Form65.eval]
  norm_num
  ring

theorem Err.linear (mem : ∀ j, j<16 → τ j∈R) {a c : Five}
    (h : Err R T (τ 13) (τ 13*(polynomial c).eval τ))
    (ma : good131 (polynomial a)=true) (mc : good131 (carry a c)=true) :
    Err R T (τ 13) (τ 13*(polynomial (convolution a c)).eval τ) := by
  have g := h.mul (permitted mem _ ma)
  have w : Err R T (τ 13) (τ 13^6*(carry a c).eval τ) := ⟨0,R.zero_mem,_,permitted mem _ mc,by ring⟩
  rw [mul5]
  convert g.sub w using 1
  ring

theorem sub5 (τ : ℕ → K) (a c d₀ h : Five) :
    (polynomial (byTerm a c d₀ h)).eval τ =
      (polynomial a).eval τ - (polynomial c).eval τ - (polynomial d₀).eval τ - (polynomial h).eval τ := by
  simp only [polynomial,byTerm,vv,Form65.eval,Drift4d.sub,Drift4d.neg]
  push_cast
  ring

theorem horner5 (τ : ℕ → K) (q : Five) : (polynomial q).eval τ =
    (q 0).eval τ+τ 13*((q 1).eval τ+τ 13*((q 2).eval τ+τ 13*((q 3).eval τ+τ 13*(q 4).eval τ))) := rfl

theorem combine (mem : ∀ j, j<16 → τ j∈R) (sq : τ 0^2 = -1)
    {a c d₀ h v l : Five} {out : Form65}
    (pa : Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial a).eval τ))
    (pc₀ : Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial c).eval τ))
    (pd : Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial d₀).eval τ))
    (ph : Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial h).eval τ))
    (re : exact133 (sub (polynomial v) out)=true)
    (ml : good131 (polynomial l)=true)
    (cols : ∀ i, i<5 → exact133 (atDegree (byTerm a c d₀ h) v l i)=true) :
    Err R (τ 9*τ 10) (τ 13) (τ 13*out.eval τ) := by
  have z₀ := exact_spec133 sq _ re
  rw [read_sub] at z₀
  have h0 := ((pa.sub pc₀).sub pd).sub ph
  rw [←mul_sub,←mul_sub,←mul_sub,←sub5] at h0
  let q := byTerm a c d₀ h
  have vals (i : ℕ) (p : i<5) :
      (q i).eval τ=(v i).eval τ + τ 9*τ 10*(l i).eval τ := by
    have t := exact_spec133 sq _ (cols i p)
    rw [atDegree,read_sub] at t
    exact sub_eq_zero.mp t
  have eval0 : (polynomial q).eval τ=(polynomial v).eval τ + τ 9*τ 10*(polynomial l).eval τ := by
    simp only [horner5,vals 0 (by decide),vals 1 (by decide),
      vals 2 (by decide),vals 3 (by decide),vals 4 (by decide)]
    ring
  have g : Err R (τ 9*τ 10) (τ 13) (τ 13 * (τ 9*τ 10*(polynomial l).eval τ)) :=
    ⟨_,R.mul_mem (mem 13 (by decide)) (permitted mem _ ml),0,R.zero_mem,by ring⟩
  change Err _ _ _ (τ 13*(polynomial q).eval τ) at h0
  rw [eval0,sub_eq_zero.mp z₀,mul_add] at h0
  simpa only [add_sub_cancel_right] using h0.sub g

end Face4o
end QSR.Integration.Ord.AxisField.Lower
