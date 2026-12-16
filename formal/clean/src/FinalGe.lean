import MarksGe
import CarryGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

variable {r : Remaining}


theorem same_conflict (rows : FieldRows h r) {co : ConstantsIn O} {v T : ResidueField O}
    (st : Equal0v.Stationary h r O co v v T)
    (nt : T≠0) (pr : profile m r) (lab : Strong0aa.StrongLabels m r) : False := by
  obtain ⟨w,t,s,_⟩ := center st nt pr
  exact s.unpaired lab (s.reading rows)

theorem unit_conflict (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S)
    {J : ValuationSubring K} (cj : ConstantsIn J) {κ : ResidueField J}
    (yp : mass h∉J) (rk : Reduces J (k h) κ) (nz : κ≠0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,t,v,e⟩ := mixed rows ends td co out ix cs s cj yp rk nz
  have pr := (physical_end r rows ends cs s.1 s.2.1 s.2.2).2.1.1
  have nt : t≠0 := by rintro rfl;norm_num at e
  obtain ⟨u,a,p,rfl⟩ := center v nt pr
  have z : a^2=1/38 := by
    apply (putConstant co).injective
    rw [map_pow,e,map_div₀,map_one,map_ofNat]
  have b := (p.reading rows).1
  rw [z] at b
  norm_num at b

theorem residual (rows : FieldRows h r) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    (nt : torque h∉O) (pr : profile m r) (lab : Strong0aa.StrongLabels m r) :
    ∃ w x t, Equal0v.Stationary h r O co w x t ∧ x≠0 ∧ t≠0 ∧
      ((3*x=2*w ∧ t^2= -1 ∧ ShearGd.datum m r= -46) ∨
       (16*x=7*w ∧ t^2=1/32 ∧ ShearGd.datum m r= -175/16)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,v,nx,nz,p⟩ := tag td co out ix nt pr
  rcases p with ⟨rfl,_⟩|⟨h1,h2,e⟩|⟨h1,h2,e⟩
  · exact (same_conflict rows v nz pr lab).elim
  · refine ⟨w,x,t,v,nx,nz,.inl ⟨h1,h2,?_⟩⟩
    apply Complex.ofReal_injective
    apply (putConstant co).injective
    rw [e,Complex.ofReal_neg,Complex.ofReal_ofNat,map_neg,map_ofNat]
  · refine ⟨w,x,t,v,nx,nz,.inr ⟨h1,h2,?_⟩⟩
    apply Complex.ofReal_injective
    apply (putConstant co).injective
    rw [e,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_ofNat,
      map_div₀,map_neg,map_ofNat,map_ofNat]

end QSR.Integration.Ord.AxisField.Lower.FastGe
