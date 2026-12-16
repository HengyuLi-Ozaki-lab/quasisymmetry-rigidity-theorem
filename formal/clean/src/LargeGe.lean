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

theorem short_of_ratio {z u : K} (nz : z≠0) (s : short h O z) (m : u/z∈O) :
    short h O u := by
  unfold short
  convert smulW1f s (O.pow_mem m 2) using 1
  field_simp <;> ring

theorem bad_choice {u v : K} (n : ¬(short h O u ∧ short h O v)) :
    ∃ z : K, (z=u ∨ z=v) ∧ ¬short h O z ∧ u/z∈O ∧ v/z∈O := by
  by_cases a : u=0
  · have m : short h O u := by unfold short;rw [a,zero_pow (by decide : 2≠0),mul_zero];exact Reduces.zero O
    have w : ¬short h O v := fun h=>n ⟨m,h⟩
    exact ⟨v,.inr rfl,w,by rw [a,zero_div];exact O.zero_mem,
      by rw [div_self (dominant h O w).1];exact O.one_mem⟩
  by_cases b : v=0
  · have m : short h O v := by unfold short;rw [b,zero_pow (by decide : 2≠0),mul_zero];exact Reduces.zero O
    exact ⟨u,.inl rfl,fun h=>n ⟨h,m⟩,by rw [div_self a];exact O.one_mem,
      by rw [b,zero_div];exact O.zero_mem⟩
  rcases O.mem_or_inv_mem (u/v) with r|r
  · exact ⟨v,.inr rfl,fun j=>n ⟨short_of_ratio b j r,j⟩,r,by rw [div_self b];exact O.one_mem⟩
  · rw [inv_div] at r
    exact ⟨u,.inl rfl,fun j=>n ⟨j,short_of_ratio a j r⟩,by rw [div_self a];exact O.one_mem,r⟩

theorem Probe.fraction {z : K} (p : Probe h O) (M : p.M=z⁻¹) (nz : z≠0)
    (sz : Reduces O z 0) (d : Reduces O (δ z/z) (putConstant p.co (-p.ν))) :
    p.Good z := by
  have v := (d.neg).sub (p.co.specialize p.ν)
  rw [map_neg,neg_neg,sub_self] at v
  refine ⟨sz,?_,?_⟩
  · rw [M,show z⁻¹*z^2=z from by field_simp <;> ring]
    exact sz
  · unfold drift
    rw [M,Derivation.leibniz_inv,smul_eq_mul]
    convert v using 1
    unfold c
    field_simp <;> ring

theorem Probe.Good.dominated {p : Probe h O} {z y : K} (g : p.Good z)
    (nz : z≠0) (m : y/z∈O) : p.Good y := by
  have a := g.times m
  rwa [mul_div_cancel₀ _ nz] at a

theorem Tangent.broken (g : Tangent h O w x t)
    (n : ¬(short h O (X h-c x) ∧ short h O (torque h/k h-c t)))
    (j : ℂ) (scale : x=j*w) :
    ∃ (a : Position h O w x t) (q : ℚ), a.θ=0 ∧ a.S=0 ∧ a.d=q*j ∧
    0<q ∧ 2*q≤1 ∧ (a.U≠0 ∨ a.T≠0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mt := div_mem (torsion_mem h) mk
  have sx := g.rx.sub (g.co.specialize x)
  have st := g.rt.sub (g.co.specialize t)
  rw [sub_self] at sx st
  obtain ⟨z,f,bz,bx,bt⟩ := bad_choice n
  have mz : z∈intrinsic h := by
    rcases f with rfl|rfl
    · exact sub_mem mx ((intrinsic h).algebraMap_mem x)
    · exact sub_mem mt ((intrinsic h).algebraMap_mem t)
  have sz : Reduces O z 0 := by rcases f with rfl|rfl;exact sx;exact st
  obtain ⟨nz,iv⟩ := dominant h O bz
  obtain ⟨q,pos,bd,dv⟩ := g.slope mz sz bz
  obtain ⟨Λ⟩ := projection g.base g.rx g.nx
  let p : Probe h O := ⟨g.co,g.base.tng.2.2.1,Λ,z⁻¹,inv_mem mz,(q:ℂ)*x⟩
  have pp : p.M=z⁻¹ := rfl
  have gd := p.fraction pp nz sz (by rw [neg_mul] at dv;exact dv)
  have z0 : Reduces O (p.M/k h) 0 := by
    rw [pp]
    convert smulW1f sz iv using 1
    field_simp <;> ring
  have ek : p.Jet (k h)⁻¹ 0 0 := by
    refine ⟨inv_mem mk,?_,?_⟩
    · rw [show c 0=0 from map_zero _,sub_zero]
      apply gd.dominated nz
      convert as_member z0 using 1
      rw [pp]
      field_simp <;> ring
    · rw [show c 0=0 from map_zero _,sub_zero,←div_eq_mul_inv]
      exact Λ.tiny z0
  have bw : Reduces O (p.M*(W h-c w)) 0 := by
    convert smulW1f z0 g.shear using 1
    field_simp <;> ring
  have sw : p.Jet (W h) w 0 := by
    refine ⟨mw,?_,Λ.tiny bw⟩
    apply gd.dominated nz
    rw [pp,mul_comm,←div_eq_mul_inv] at bw
    exact as_member bw
  let U := Λ.read (p.M*(X h-c x))
  let V := Λ.read (p.M*(torque h/k h-c t))
  have vx : p.Jet (X h) x U := ⟨mx,gd.dominated nz bx,rfl⟩
  have vt : p.Jet (torque h/k h) t V := ⟨mt,gd.dominated nz bt,rfl⟩
  have nn : U≠0 ∨ V≠0 := by
    have a : Λ.read (p.M*z)≠0 := by rw [pp,inv_mul_cancel₀ nz,Λ.norm];exact one_ne_zero
    rcases f with rfl|rfl
    · exact .inl a
    · exact .inr a
  have eq : p.ν = (q:ℂ)*j*w := by
    change (q:ℂ)*x=_
    rw [mul_assoc,←scale]
  exact ⟨⟨p,(q:ℂ)*j,0,0,U,V,eq,as_member z0,ek,sw,vx,vt⟩,q,rfl,rfl,rfl,pos,bd,nn⟩

end QSR.Integration.Ord.AxisField.Lower.FastGe
