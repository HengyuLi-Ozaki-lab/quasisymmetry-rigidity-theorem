import JetTj
import LiftGi
import ApproxTi
import MakeTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}

theorem clock (g : FreeTb h r O w t) :
    Normal0as.Clock (intrinsic h) O (k h)⁻¹ (partialD (k h)⁻¹) ∧
    ∀ x∈intrinsic h, δ x= -(X h)*((k h)⁻¹*partialD (k h)⁻¹ x) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ns : (k h)⁻¹≠0 := inv_ne_zero (inc_ne (curvature_nonzero h))
  have ms : (k h)⁻¹∈intrinsic h := inv_mem (intrinsic_jets h 0).1
  have e : δ (k h)⁻¹= -((k h)⁻¹*X h) := by
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    rw [Derivation.leibniz_inv,smul_eq_mul,X]
    field_simp;ring_nf;exact Or.inl True.intro
  have n := g.tangent.nx
  have nx := g.st.rx.nonzero n
  have ne : δ (k h)⁻¹≠0 := by rw [e];exact neg_ne_zero.mpr (mul_ne_zero ns nx)
  have inv : (X h)⁻¹∈O := by
    have z := (Reduces.one O).div g.st.rx n
    rw [one_div] at z
    exact as_member z
  have act (z : K) : (k h)⁻¹*partialD (k h)⁻¹ z= -((X h)⁻¹*δ z) := by
    change (k h)⁻¹*((δ (k h)⁻¹)⁻¹*δ z)=_
    rw [e,inv_neg,mul_inv,neg_mul,mul_neg,←mul_assoc,←mul_assoc,mul_inv_cancel₀ ns,one_mul]
  have hd (z : K) : δ z= -(X h)*((k h)⁻¹*partialD (k h)⁻¹ z) := by
    rw [act,neg_mul_neg,mul_inv_cancel_left₀ nx]
  refine ⟨⟨g.co,ms,g.eta,inv_mul_cancel₀ ne,partial_field ms (intrinsic_stable h),?_,?_,?_⟩,
    fun x _ => hd x⟩
  · intro z mz iz
    rw [act,mul_comm]
    simpa only [neg_zero] using (smulW1f (g.st.base.still z mz iz) inv).neg
  · intro z mz
    have u := g.st.base.tng.2.2.1 z mz
    rw [one_mul] at u
    rw [act,neg_div,mul_div_assoc]
    exact O.toSubring.neg_mem (O.mul_mem _ _ inv u)
  · intro z mz nz iz d rd
    have v := g.st.rx.neg.mul rd
    rw [←mul_div_assoc,←hd] at v
    obtain ⟨q,pos,eq⟩ := g.st.base.strict mz nz iz v g.st.rx
    refine ⟨q,pos,mul_left_cancel₀ (neg_ne_zero.mpr n) ?_⟩
    rw [eq];ring

theorem Scale.lift (p : Scale h O) (g : FreeTb h r O w t)
    {x : K} {a : ℂ} (mx : x∈intrinsic h) (rx : Reduces O x (putConstant p.co a))
    (reg : Normal0as.Bound O p.D p.j x) (m : p.D^[p.j] x/p.z∈O) :
    ∃ b : ℂ, p.Jet x a b := by
  obtain ⟨v,u⟩ := FastGi.residue_lift g.st.base
    (div_mem (p.p.iter mx p.j) p.p.mz) p.p.ms p.p.ns p.p.ts m
  exact ⟨v,mx,reg,rx,u⟩

theorem Scale.range (p : Scale h O) (sm : Reduces O ((k h)⁻¹*p.z) 0) :
    ∃ q : ℚ, p.d=(q:ℂ) ∧ (p.j:ℚ)-1<q ∧ q<(p.j:ℚ) ∧ q<2 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have low := p.p.strict _ (mul_mem p.p.ms p.p.mz) (mul_ne_zero p.p.ns p.p.nz) sm _
    (ReadingTi.mulRate p.p.ns p.p.nz (ReadingTi.baseRate p.p.toClock) p.p.rate)
  obtain ⟨u,hu,eu⟩ := low
  have inv : Reduces O p.z⁻¹ 0 := by simpa only [one_div] using p.p.small O.one_mem
  have rat := ReadingTi.divRate one_ne_zero p.p.nz
      (show Reduces O ((k h)⁻¹*p.D 1/1) 0 by
        rw [show p.D 1=0 by simpa only [map_one] using p.D.map_algebraMap (1:ℂ),mul_zero,zero_div]
        exact Reduces.zero O) p.p.rate
  rw [one_div] at rat
  have top := p.p.strict _ (inv_mem p.p.mz) (inv_ne_zero p.p.nz) inv _ rat
  obtain ⟨v,hv,ev⟩ := top
  obtain ⟨q,_,eq⟩ := p.p.good
  have f : p.d=(q:ℂ) := (putConstant p.co).injective (by rw [map_ratCast];exact eq)
  have e0 : 1+(q-(p.j:ℚ))=u := by rw [eq] at eu;exact_mod_cast eu
  have e1 : 0-(q-(p.j:ℚ))=v := by rw [eq] at ev;exact_mod_cast ev
  have jj : (p.j:ℚ)≤2 := by exact_mod_cast p.u₂
  exact ⟨q,f,by linarith,by linarith,by linarith⟩

end QSR.Integration.Ord.AxisField.Lower.FractionTj
