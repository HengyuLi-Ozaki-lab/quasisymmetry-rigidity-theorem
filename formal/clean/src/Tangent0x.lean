import Values0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}

def Tangent (h : Ready u m) (r : Remaining) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h∉O → X h∈O →
  ∃ w x t p, Equal0v.Stationary h r O co w x t ∧ x≠0 ∧
    Reduces O (P h/k h) p ∧ (x-2*w)*p=4*putConstant co (m.a:ℂ)*w*t ∧
    (p=0 ↔ t=0) ∧ (P h∈O ↔ t=0) ∧ (torque h∈O ↔ t=0) ∧
    (t=0 → (x=w ∨ 2*x=w) ∧
      ∃ v z, Reduces O (torque h) v ∧ Reduces O (P h) z ∧
      (x-w)*z+putConstant co (m.a:ℂ)*w*(putConstant co (m.lam:ℂ)-2*v)=0) ∧
    (t≠0 → x=w ∨ (2*t^2*w+9*x-4*w=0 ∧ (16*x=7*w ∨ 3*x=2*w)))

theorem tangent {r : Remaining} (modes : Fast0w.Modes h r) : Tangent h r := by
  intro O co out mx
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,V,nx,ms⟩ := modes O co out mx
  have bd (ht : t=0) : torque h∈O ∧ (x=w ∨ 2*x=w) :=
    (ms.resolve_right (fun c => c.1 ht)).2
  have ng (nt : t≠0) := (ms.resolve_left (fun c => nt c.1)).2
  have q : x=w ∨ 2*x=w ∨ 16*x=7*w ∨ 3*x=2*w := by
    rcases ms with ⟨_,_,j|j⟩|⟨_,j|⟨_,j⟩⟩
    · exact .inl j
    · exact .inr (.inl j)
    · exact .inl j
    · exact .inr (.inr j)
  obtain ⟨p,rp,eq⟩ := scaled V.base V.rx V.rt q
  have iffP := regular_iff V.base V.rx V.rt q bd
  obtain ⟨s,one,_,small⟩ := pole_inverse out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have div0 (z : K) (iz : z∈O) : Reduces O (z/k h) 0 := by
    rw [div_eq_mul_inv,mul_comm]
    exact smulW1f sk iz
  refine ⟨w,x,t,p,V,nx,rp,eq,⟨?_,fun e => rp.unique (div0 _ (iffP.mpr e))⟩,
    iffP,⟨fun mt=>V.rt.unique (div0 _ mt),fun e => (bd e).1⟩,?_,ng⟩
  · intro z
    rw [z,mul_zero] at eq
    have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    exact (mul_eq_zero.mp eq.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (show (4:ResidueField O)≠0 by norm_num) na) V.base.nw)
  · intro ht
    obtain ⟨z,v,rz,rv,e⟩ := unscaled V.base V.rx (bd ht).1 (bd ht).2
    exact ⟨(bd ht).2,v,z,rv,rz,e⟩

theorem tangent_iff {r : Remaining} (td : Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) :
    P h∈O ↔ torque h∈O := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ip,it,_⟩ := td O co out ix
  exact ip.trans it.symm

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
