import FeedTe
import InitialTe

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

open Up

noncomputable def devTe (h : Ready u m) (f : K) (a b : ℂ) := k h*(f-c a)-c b

theorem dev_memTe {f : K} (mf : f∈intrinsic h) (a b : ℂ) : devTe h f a b ∈ intrinsic h :=
  sub_mem (mul_mem (intrinsic_jets h 0).1 (sub_mem mf ((intrinsic h).algebraMap_mem _)))
    ((intrinsic h).algebraMap_mem _)

theorem Tangent.zoom (g : Tangent h O w x t) {s U V ρ : ℂ}
    (scale : x=ρ*w)
    (sw : orderOne h O (devTe h (W h) w s))
    (rx : Reduces O (k h*(X h-c x)) (putConstant g.co U))
    (rt : Reduces O (k h*(torque h/k h-c t)) (putConstant g.co V))
    (n : ¬(orderOne h O (devTe h (X h) x U) ∧ orderOne h O (devTe h (torque h/k h) t V))) :
    ∃ (a : Slot h O w x t) (q : ℚ), a.θ=0 ∧ a.S=0 ∧ a.d=((q:ℂ)+1)*ρ ∧
      0<q ∧ q<1 ∧ (a.U≠0 ∨ a.T≠0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mt := div_mem (torsion_mem h) mk
  have sx := rx.sub (g.co.specialize U)
  have st := rt.sub (g.co.specialize V)
  rw [sub_self] at sx st
  obtain ⟨z,f,bz,bx,bt⟩ := lead_choice n
  have mz : z∈intrinsic h := by
    rcases f with rfl|rfl
    · exact dev_memTe mx _ _
    · exact dev_memTe mt _ _
  have sz : Reduces O z 0 := by rcases f with rfl|rfl;exact sx;exact st
  obtain ⟨nz,iv⟩ := leading_bad h O bz
  obtain ⟨q,pos,bd,dv⟩ := g.leading_slope mz sz bz
  obtain ⟨Λ⟩ := projection g.base g.rx g.nx
  let p : Probe h O := ⟨g.co,g.base.tng.2.2.1,Λ,z⁻¹,inv_mem mz,(q:ℂ)*x⟩
  have pp : p.M=z⁻¹ := rfl
  have gd := p.fraction pp nz sz (by rw [neg_mul] at dv;exact dv)
  have z0 : Reduces O (p.M/k h) 0 := by
    rw [pp];convert iv using 1;field_simp <;> ring
  have ni (f : K) (a : ℂ) (mf : f∈intrinsic h) (ord : orderOne h O (f-c a)) : p.Jet f a 0 := by
    have zs : Reduces O (p.M*(f-c a)) 0 := by
      convert smulW1f z0 ord using 1
      field_simp;ring
    refine ⟨mf,gd.dominated nz ?_,Λ.tiny zs⟩
    rw [pp,mul_comm,←div_eq_mul_inv] at zs
    exact as_member zs
  have eta : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.base.out)
  have ik : p.Jet (k h)⁻¹ 0 0 := ni _ _ (inv_mem mk) (by
    unfold orderOne;rw [show c 0=0 from map_zero _,sub_zero,mul_inv_cancel₀ nk];exact O.one_mem)
  let a : Shift h O := ⟨p,x,ni _ _ mx (as_member rx),ik,z0,eta⟩
  have ek : a.Jet (k h)⁻¹ 0 0 := by
    refine ⟨inv_mem mk,by rw [map_zero];exact eta,1,?_⟩
    rw [show c 0=0 from map_zero _,sub_zero,mul_inv_cancel₀ nk]
    simpa only [show c 1=1 from map_one _] using p.constant 1
  have ws : a.Jet (W h) w 0 := by
    exact ⟨mw,g.base.shear,s,ni _ s (mul_mem mk (sub_mem mw ((intrinsic h).algebraMap_mem _))) sw⟩
  let A := Λ.read (p.M*devTe h (X h) x U)
  let B := Λ.read (p.M*devTe h (torque h/k h) t V)
  have vx : a.Jet (X h) x A :=
    ⟨mx,g.rx,U,⟨mul_mem mk (sub_mem mx ((intrinsic h).algebraMap_mem _)),gd.dominated nz bx,rfl⟩⟩
  have vt : a.Jet (torque h/k h) t B :=
    ⟨mt,g.rt,V,⟨mul_mem mk (sub_mem mt ((intrinsic h).algebraMap_mem _)),gd.dominated nz bt,rfl⟩⟩
  have nn : A≠0 ∨ B≠0 := by
    have b : Λ.read (p.M*z)≠0 := by rw [pp,inv_mul_cancel₀ nz,Λ.norm];exact one_ne_zero
    rcases f with rfl|rfl
    · exact .inl b
    · exact .inr b
  have eq : a.ν = ((q:ℂ)+1)*ρ*w := by
    change (q:ℂ)*x+x=_
    rw [scale];ring
  exact ⟨⟨a,((q:ℂ)+1)*ρ,0,0,A,B,eq,ek,ws,vx,vt⟩,q,rfl,rfl,rfl,pos,bd,nn⟩

end QSR.Integration.Ord.AxisField.Lower.FastGe
