import ClockGe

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

theorem short_cross {z u : K} (g : short h O z) (f : short h O u) :
    Reduces O (k h*(z*u)) 0 := by
  by_cases nz : z=0
  · rw [nz,zero_mul,mul_zero];exact Reduces.zero O
  by_cases nu : u=0
  · rw [nu,mul_zero,mul_zero];exact Reduces.zero O
  rcases O.mem_or_inv_mem (z/u) with b|b
  · convert smulW1f f b using 1
    field_simp;ring
  · rw [inv_div] at b
    convert smulW1f g b using 1
    field_simp;ring

theorem short_of_big {z : K} (h : Ready u m) (O : ValuationSubring K)
    (b : Reduces O (k h)⁻¹ 0) (v : k h*z ∈ O) : short h O z := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold short
  convert smulW1f b (O.pow_mem v 2) using 1
  field_simp <;> ring

theorem project_value (p : Projection h O) {z : K} {s : ℂ} {co : ConstantsIn O}
    (v : Reduces O z (putConstant co s)) : p.read z=s := by
  have r := v.sub (co.specialize s)
  rw [sub_self] at r
  exact (p.move r).trans (p.constant s)

theorem Tangent.full (s : Tangent h O w x t)
    {b j : ℂ} (sw : Reduces O (k h*(W h-c w)) (putConstant s.co b))
    (scale : x=j*w)
    (sm : short h O (X h-c x) ∧ short h O (torque h/k h-c t)) :
    ∃ a : Position h O w x t, a.θ=1 ∧ a.S=b ∧ a.d=j ∧ a.p.M=k h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mt := div_mem (torsion_mem h) mk
  obtain ⟨Λ⟩ := projection s.base s.rx s.nx
  let p : Probe h O := ⟨s.co,s.base.tng.2.2.1,Λ,k h,mk,x⟩
  have pp : p.M=k h := rfl
  have pd : p.drift=k h*(X h-c x) := by
    change δ (k h)-c x*k h=_
    unfold X
    field_simp <;> ring
  have valid (z : K) (u : ℂ) (nz : Reduces O z (putConstant s.co u))
      (bz : short h O (z-c u)) : p.Good (z-c u) := by
    have v := nz.sub (s.co.specialize u)
    rw [sub_self] at v
    exact ⟨v,bz,by rw [pd,mul_assoc];exact short_cross sm.1 bz⟩
  have eta : Reduces O (k h)⁻¹ 0 :=
    (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact s.base.out)
  have ek : p.Jet (k h)⁻¹ 0 1 := by
    refine ⟨inv_mem mk,valid _ _ (by rw [map_zero];exact eta) (short_of_big h O eta ?_),?_⟩
    · rw [show c 0=0 from map_zero _,sub_zero,mul_inv_cancel₀ nk]
      exact O.one_mem
    · rw [pp,show c 0=0 from map_zero _,sub_zero,mul_inv_cancel₀ nk]
      exact Λ.norm
  have ws : p.Jet (W h) w b :=
    ⟨mw,valid _ _ s.base.shear (short_of_big h O eta s.shear),project_value Λ sw⟩
  have vx : p.Jet (X h) x (Λ.read (k h*(X h-c x))) := ⟨mx,valid _ _ s.rx sm.1,rfl⟩
  have vt : p.Jet (torque h/k h) t (Λ.read (k h*(torque h/k h-c t))) := ⟨mt,valid _ _ s.rt sm.2,rfl⟩
  have v : p.M/k h∈O := by rw [pp,div_self nk];exact O.one_mem
  exact ⟨⟨p,j,1,b,_,_,scale,v,ek,ws,vx,vt⟩,rfl,rfl,rfl,rfl⟩

end QSR.Integration.Ord.AxisField.Lower.FastGe
