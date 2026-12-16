import Shift0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
open Cone0ag Fiber0ah
variable {i e : K} {ι ξ d : ResidueField O}

theorem slow_case {n : ℕ} {α : Fin n → K}
    (gen : intrinsic h=IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (r : Remaining) (rows : FieldRows h r)
    (g : Flow h O 0 y) (ip : Reduces O (P h) π) :
    δ (P h)∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have pole := (small_iff nk).mp g.hk
  have eq (e : K) : e*δ ((k h)⁻¹)/(k h)⁻¹= -(e*X h) := by
    rw [Derivation.leibniz_inv,smul_eq_mul];unfold X;field_simp;ring
  by_cases ix : X h∈O
  · have v := pole_clockW0 gen rank g.co (inv_mem mk) pole
      (show 1*δ ((k h)⁻¹)/(k h)⁻¹∈O by rw [eq,one_mul];exact O.toSubring.neg_mem ix)
    simpa only [one_mul] using as_member (v.2 _ (P_mem h) (as_member ip))
  obtain ⟨i,ι,rot,ri,ys⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
  have iz := shifted_mem g ri rot ys ip
  apply q_controls g ri rot ip iz
  have nx : X h≠0 := fun p => ix (p.symm ▸ O.zero_mem)
  let e := -(X h)⁻¹
  have ne : e≠0 := neg_ne_zero.mpr (inv_ne_zero nx)
  have me : e∈intrinsic h := neg_mem (inv_mem (ShearGc.xmem h))
  have te : Reduces O e 0 := by
    have small := (small_iff (inv_ne_zero nx)).mpr (show ((X h)⁻¹)⁻¹∉O by rwa [inv_inv])
    simpa only [neg_zero] using small.neg
  have ux : e*X h= -1 := by unfold e;rw [neg_mul,inv_mul_cancel₀ nx]
  obtain ⟨lg,st⟩ := pole_clockW0 gen rank g.co (inv_mem mk) pole
    (show e*δ ((k h)⁻¹)/(k h)⁻¹∈O by rw [eq,ux,neg_neg];exact O.one_mem)
  obtain ⟨D,rd⟩ : ∃ D, Reduces O (e*δ e/e) D := ⟨_,Reduces.self (⟨_,lg _ me⟩:O)⟩
  rw [mul_div_cancel_left₀ _ ne] at rd
  have re : Reduces O (k h^2/e) 0 := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
    have z := (g.df.div two (by norm_num)).neg
    rw [zero_div,neg_zero,show δ (k h^2)=2*X h*k h^2 from du h] at z
    convert z using 1
    unfold e
    rw [div_neg,div_inv_eq_mul]
    ring
  have locus : Locus h O e i ι 0 (-D) 2 0 := by
    refine ⟨rot,g.co,g.hk,me,ne,te,lg,st,ri,by rwa [neg_neg],?_,?_,re⟩
    · rw [ux,div_self (by norm_num : (2:ResidueField O)≠0)];exact (Reduces.one O).neg
    rw [neg_zero];exact smulW1f te iz
  obtain ⟨t,u⟩ := locus.adjust (locus.moving gen rank ux)
  rw [zero_div] at u
  exact quietQ gen rank r rows u (.inr rfl) (by
    rw [neg_zero,zero_add]
    exact mul_ne_zero (mul_ne_zero two_ne_zero u.na) u.ni)

theorem resonance {n : ℕ} {α : Fin n → K}
    (gen : intrinsic h=IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (r : Remaining) (rows : FieldRows h r)
    (g : Flow h O f y) (ip : Reduces O (P h) π) (out : δ (P h)∉O) :
    f=2*y ∧ f≠0 ∧ Reduces O (δ (mass h)) π := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nf : f≠0 := by
    intro e;subst f;exact out (slow_case gen rank r rows g ip)
  have e : f=2*y := by
    by_contra no
    obtain ⟨i,ι,rot,ri,ys⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
    have iz := shifted_mem g ri rot ys ip
    obtain ⟨e,locus⟩ := unit_clock g nf rot ri (show y+ι*label g.co m.a=0*f by rw [ys,zero_mul])
    refine out (q_controls g ri rot ip iz (quietQ gen rank r rows locus (.inl rfl) ?_))
    change - -f+2*label g.co m.a*ι≠0
    intro v
    exact no (by linear_combination v-2*ys)
  have d := (small_rates g ip).2.2
  rw [←e,mul_div_cancel_right₀ _ nf] at d
  exact ⟨e,nf,d⟩

end QSR.Integration.Ord.AxisField.Lower.Finite0an
