import Laws0bc
import Result0y
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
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

open Time0t Time0u
open Scale0at (deriv)
variable {w x t : ResidueField O} {co : ConstantsIn O}

noncomputable def time (h : Ready u m) := (U₀ h)⁻¹
noncomputable def speed (h : Ready u m) := -2*X h

theorem time_rate (h : Ready u m) : δ (time h)=speed h*time h := by
  have nz : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  unfold time speed
  rw [Derivation.leibniz_inv,smul_eq_mul,du]
  field_simp
  ring

theorem moves (h : Ready u m) (ns : time h≠0) (nx : speed h≠0) (v : K) :
    time h * deriv (time h) v = δ v / speed h := by
  change time h * ((δ (time h))⁻¹*δ v)=_
  rw [time_rate]
  field_simp
  ring

structure Site (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (w x t : ResidueField O) : Prop extends Clock (intrinsic h) O (time h) (deriv (time h)) where
  shear : Reduces O (W h) w
  sq : w^2= -FaceZ.constant h co
  nw : w≠0
  rx : Reduces O (X h) x
  rt : Reduces O (torque h) t
  hx : 2*x=w
  nx : speed h≠0

theorem site (g : Base h O co w) (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h) t) (hx : 2*x=w) : Site h O co w x t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nx : x≠0 := right_ne_zero_of_mul (hx.symm ▸ g.nw)
  have nw := g.nw
  have nU : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have ns : time h≠0 := inv_ne_zero nU
  have ms : time h∈intrinsic h := inv_mem (Bound0y.u_mem h)
  have sm : Reduces O (time h) 0 := by
    obtain ⟨v,e,_,q⟩ := pole_inverse g.out
    have a : Reduces O (k h)⁻¹ 0 := ⟨v,eq_inv_of_mul_eq_one_left e,q⟩
    simpa only [time,U₀,inv_pow,zero_pow (by decide : (2:ℕ)≠0)] using a.pow 2
  have rs : Reduces O (speed h) (-w) := by
    simpa only [speed,neg_mul,show (1:K)+1=2 by norm_num,show (1:ResidueField O)+1=2 by norm_num,hx] using
      (((Reduces.one O).add (Reduces.one O)).neg.mul rx)
  have sn := neg_ne_zero.mpr nw
  have nv := rs.nonzero sn
  have nd : δ (time h)≠0 := by rw [time_rate]; exact mul_ne_zero nv ns
  have info (z : K) (mz : z∈intrinsic h) : δ z/z∈O := by
    simpa only [one_mul] using g.tng.2.2.1 _ mz
  refine ⟨⟨co,ms,sm,?_,?_,?_,?_,?_⟩,g.shear,g.sq,nw,rx,rt,hx,nv⟩
  · exact inv_mul_cancel₀ nd
  · intro v mv
    exact mul_mem (inv_mem (intrinsic_stable h _ ms)) (intrinsic_stable h _ mv)
  · intro v mv iv
    rw [moves h ns nv]
    simpa only [zero_div] using (g.still v mv iv).div rs sn
  · intro v mv
    rw [moves h ns nv,div_right_comm,div_eq_mul_inv]
    exact O.mul_mem _ _ (info v mv) (as_member (rs.inv sn))
  · intro v mv nz tv y ry
    obtain ⟨β,b⟩ : ∃ β, Reduces O (δ v/v) β := ⟨_,Reduces.self (⟨_,info v mv⟩:O)⟩
    obtain ⟨r,pr,hr⟩ := g.strict mv nz tv b rx
    rw [moves h ns nv,div_right_comm] at ry
    refine ⟨r/2,by positivity,?_⟩
    rw [ry.unique (b.div rs sn),hr,←hx]
    push_cast
    field_simp
    ring

theorem scene (r : Remaining) (co : ConstantsIn O)
    (pr : Bound0y.Result h r O co) (d : Bound0y.diff m r=1) :
    ∃ w x t, Site h O co w x t := by
  obtain ⟨_,w,x,t,g,j,y,c,rt,_,_,_,_,_,_,hx⟩ := pr
  have eq : 2*x=w := by
    rcases hx with ⟨_,bad,_⟩|⟨z,_⟩
    · linarith
    · exact z
  exact ⟨w,x,t,site c.base c.rx rt eq⟩

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
