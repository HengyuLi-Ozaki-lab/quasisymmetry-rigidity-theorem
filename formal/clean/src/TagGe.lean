import Conflict0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 95000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

section
variable {F : Type} [Field F] [CharZero F] {x t w ξ : F}

def pattern (w x t ξ : F) : Prop :=
  (x=w ∧ ξ=2+72*t^2) ∨
  (3*x=2*w ∧ t^2= -1 ∧ ξ= -46) ∨
  (16*x=7*w ∧ t^2=1/32 ∧ ξ= -175/16)

theorem classes (nw : w≠0)
    (link : (ξ+22)*w=24*x+24*t^2*(4*x-w))
    (modes : x=w ∨ (2*t^2*w+9*x-4*w=0 ∧ (16*x=7*w ∨ 3*x=2*w))) :
    pattern w x t ξ := by
  rcases modes with y|⟨s,y|y⟩
  · refine .inl ⟨y,?_⟩
    apply mul_right_cancel₀ nw
    linear_combination link+(24+96*t^2)*y
  · have z : t^2=1/32 := by
      apply mul_right_cancel₀ nw
      linear_combination s/2-9*y/32
    refine .inr (.inr ⟨y,z,?_⟩)
    rw [z] at link
    apply mul_right_cancel₀ nw
    linear_combination link+27*y/16
  · have z : t^2= -1 := by
      apply mul_right_cancel₀ nw
      linear_combination s/2-3*y/2
    refine .inr (.inl ⟨y,z,?_⟩)
    rw [z] at link
    apply mul_right_cancel₀ nw
    linear_combination link-24*y

theorem shear
    (v : pattern w x t ξ) (z : ξ=74/19) : x=w ∧ t^2=1/38 := by
  rcases v with ⟨e,m⟩|⟨_,_,e⟩|⟨_,_,e⟩
  · exact ⟨e,by linear_combination (z-m)/72⟩
  · rw [e] at z;norm_num at z
  · rw [e] at z;norm_num at z

end

theorem connect (v : Equal0v.Stationary h r O co w x t)
    (pr : profile m r) :
    (putConstant co (ShearGd.datum m r:ℂ)+22)*w=24*x+24*t^2*(4*x-w) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  have sq : w^2= -(φ m.a*φ m.b) := by
    change w^2= -(putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ))
    rw [←map_mul];exact v.base.sq
  have ev : φ m.b*(φ m.a*φ (r.p₂ 0)-φ m.b*φ (r.p₂ 2)-φ (r.p₂ 1)*w)+
           2*w*x+2*t^2*w*(4*x-w)=0 := v.even
  rw [show r.p₂ 1=0 from pr.1,map_zero,zero_mul,sub_zero] at ev
  have ct : φ (ShearGd.datum m r)+22=12*(φ (r.p₂ 0)-φ m.b*φ (r.p₂ 2)/φ m.a) := by
    rw [show ShearGd.datum m r=12*Bound0y.diff m r-22 from Bound0y.strong_tag pr]
    unfold Bound0y.diff
    rw [map_sub,map_mul,map_sub,map_div₀,map_mul,map_ofNat,map_ofNat,sub_add_cancel]
  change (φ (ShearGd.datum m r)+22)*w=_
  rw [ct]
  apply mul_left_cancel₀ v.base.nw
  have ax := div_mul_cancel₀ (φ m.b*φ (r.p₂ 2)) ((map_ne_zero φ).mpr m.a_ne)
  linear_combination -12*ev+12*(φ (r.p₂ 0)-φ m.b*φ (r.p₂ 2)/φ m.a)*sq+12*φ m.b*ax

theorem tag (td : Tangent h r) (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    (nt : torque h∉O) (pr : profile m r) :
    ∃ w x t, Equal0v.Stationary h r O co w x t ∧ x≠0 ∧ t≠0 ∧
      pattern w x t (putConstant co (ShearGd.datum m r:ℂ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,_,v,nx,_,_,_,_,iffT,_,ms⟩ := td O co out ix
  have nz : t≠0 := fun z => nt (iffT.mpr z)
  exact ⟨w,x,t,v,nx,nz,classes v.base.nw (connect v pr) (ms nz)⟩

theorem mixed (rows : FieldRows h r) (ends : EndsW0j h) (td : Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S)
    {J : ValuationSubring K} (cj : ConstantsIn J) {κ : ResidueField J}
    (yp : mass h∉J) (rk : Reduces J (k h) κ) (nz : κ≠0) :
    ∃ w t, Equal0v.Stationary h r O co w w t ∧ t^2=1/38 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nt : torque h∉O := fun it =>
    Bound0y.unit_conflict rows ends td co out ix it cs s cj yp rk nz
  have pr := (physical_end r rows ends cs s.1 s.2.1 s.2.2).2.1.1
  obtain ⟨w,x,t,v,_,_,conditions⟩ := tag td co out ix nt pr
  obtain ⟨g,gen⟩ := generator h v.base.closed
  have d := ShearGb.unit_clock gen v.base.rank r rows cj yp rk nz
  obtain ⟨i,ι,f⟩ := ShearGd.origin r rows d
  obtain ⟨_,_,_,_,eq,_⟩ := ShearGd.endpoint r rows f
  have id : putConstant co (ShearGd.datum m r:ℂ)=74/19 := by
    rw [eq,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,map_div₀,map_ofNat,map_ofNat]
  obtain ⟨rfl,z⟩ := shear conditions id
  exact ⟨_,_,v,z⟩

end QSR.Integration.Ord.AxisField.Lower.FastGe
