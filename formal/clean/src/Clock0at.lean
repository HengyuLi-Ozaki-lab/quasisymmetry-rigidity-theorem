import Packets0at
import Proof0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

noncomputable def deriv (s : K) : Derivation ℂ K K := (δ s)⁻¹ • δ

structure Scene (h : Ready u m) (O : ValuationSubring K) (s : K)
    (w t : ResidueField O) : Prop extends Clock (intrinsic h) O s (deriv s) where
  eq : s^2= -4/(k h)^2
  rate : δ s= -(s*X h)
  rate0 : Reduces O (δ s) 1
  rw : Reduces O (W h) w
  rt : Reduces O (torque h) t

variable {w t : ResidueField O}

theorem ClockOf (g : MovingW0j h O (X h)⁻¹ 1) (ms : s∈intrinsic h)
    (sm : Reduces O s 0) (e : δ s= -(s*X h)) (ne : δ s≠0) :
    Clock (intrinsic h) O s (deriv s) := by
  have ns : s≠0 := by intro r;rw [r,map_zero] at ne;exact ne rfl
  have act (x : K) : s*deriv s x= -((X h)⁻¹*δ x) := by
    change s*((δ s)⁻¹*δ x)=_
    rw [e,inv_neg,mul_inv]
    rw [neg_mul,mul_neg,← mul_assoc,← mul_assoc,mul_inv_cancel₀ ns,one_mul]
  refine ⟨g.co,ms,sm,?_,?_,?_,?_,?_⟩
  · exact inv_mul_cancel₀ ne
  · intro x hx
    exact mul_mem (inv_mem (intrinsic_stable h _ ms)) (intrinsic_stable h _ hx)
  · intro x hx ix
    rw [act]
    simpa only [neg_zero] using (g.still _ hx ix).neg
  · intro x hx
    rw [act,neg_div]
    exact O.toSubring.neg_mem (g.log _ hx)
  · intro x hx nx ix r hr
    rw [act,neg_div] at hr
    have v := hr.neg
    rw [neg_neg] at v
    simpa only [neg_neg] using g.strict x hx nx ix _ v

theorem orient (g : MovingW0j h O (X h)⁻¹ 1) {d : ResidueField O}
    (rd : Reduces O (X h/k h) d) (sq : d^2 = -(1/4)) :
    ∃ s, s∈intrinsic h ∧ Reduces O s 0 ∧ s^2 = -4/(k h)^2 ∧ δ s= -(s*X h) ∧
      Reduces O (δ s) 1 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let c := (2:ℂ)*Complex.I
  have ec : c^2 = -4 := by
    rw [show c=2*Complex.I from rfl,mul_pow,Complex.I_sq]
    norm_num
  have hc : (putConstant g.co c)^2= -4 := by
    rw [← map_pow,ec,map_neg,map_ofNat]
  have z : (putConstant g.co c*d)^2=1 := by rw [mul_pow,hc,sq];norm_num
  have val : ∃ u : ℂ, u^2= -4 ∧ -(putConstant g.co u*d)=1 := by
    rcases sq_eq_one_iff.mp z with h|h
    · exact ⟨-c,by rw [neg_sq,ec],by rw [map_neg,neg_mul,neg_neg,h]⟩
    · exact ⟨c,ec,by rw [h,neg_neg]⟩
  obtain ⟨v,ev,hv⟩ := val
  let C := algebraMap ℂ K v
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have e : δ (C/(k h))= -(C*(X h/k h)) := by
    dsimp [C]
    rw [div_eq_mul_inv,Derivation.leibniz,Derivation.map_algebraMap,Derivation.leibniz_inv,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,X]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  refine ⟨C/k h,div_mem ((intrinsic h).algebraMap_mem v) (intrinsic_jets h 0).1,?_,?_,?_,?_⟩
  · rw [div_eq_mul_inv]
    simpa only [mul_zero] using (g.co.specialize v).mul g.st
  · rw [div_pow,show C^2= -4 by rw [show C=algebraMap ℂ K v from rfl,← map_pow,ev,map_neg,map_ofNat]]
  · rw [e];ring
  · rw [e]
    exact hv ▸ ((g.co.specialize v).mul rd).neg

theorem scene (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : Time0s.StrongEnd h O) :
    ∃ (s : K) (w t : ResidueField O), Scene h O s w t ∧
      2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0 ∧ GainsN1s h O := by
  obtain ⟨out,bad,mw⟩ := strong
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨iv,eq,d,md,sq⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨gn,head⟩ := common_checkedT1 r rows expansionFastT1 QSR.Integration.closedY O 1 mv ok
  obtain ⟨w,rw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  have it : torque h∈O := torsionN1p co mv.st iv
  obtain ⟨b,rb⟩ : ∃ b, Reduces O (torque h) b := ⟨_,Reduces.self (⟨_,it⟩:O)⟩
  obtain ⟨s,ms,sm,ee,rate,v⟩ := orient mv md sq
  exact ⟨s,w,b,⟨ClockOf mv ms sm rate (v.nonzero one_ne_zero),ee,rate,v,rw,rb⟩,head co w rw,gn⟩

end QSR.Integration.Ord.AxisField.Lower.Scale0at
