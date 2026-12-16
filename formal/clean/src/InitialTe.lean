import FinalTc
import LiftGi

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


def orderOne (h : Ready u m) (O : ValuationSubring K) (z : K) : Prop := k h*z∈O

theorem leading_bad {z : K} (h : Ready u m) (O : ValuationSubring K)
    (n : ¬orderOne h O z) : z≠0 ∧ Reduces O (k h*z)⁻¹ 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : z≠0 := by
    rintro rfl
    apply n
    unfold orderOne
    rw [mul_zero]
    exact O.zero_mem
  exact ⟨nz,(small_iff (inv_ne_zero (mul_ne_zero nk nz))).mpr (by rw [inv_inv];exact n)⟩

theorem Tangent.leading_slope (g : Tangent h O w x t) {z : K} (mz : z∈intrinsic h)
    (sz : Reduces O z 0) (n : ¬orderOne h O z) :
    ∃ q : ℚ, 0<q ∧ q<1 ∧ Reduces O (δ z/z) (putConstant g.co (-(q:ℂ)*x)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨nz,iv⟩ := leading_bad h O n
  have mz' : (k h*z)⁻¹∈intrinsic h := inv_mem (mul_mem (intrinsic_jets h 0).1 mz)
  have nz' := inv_ne_zero (mul_ne_zero nk nz)
  have rz := g.base.tng.2.2.1 _ mz
  rw [one_mul] at rz
  have v := Reduces.self (⟨_,rz⟩:O)
  obtain ⟨q,p,eq⟩ := g.base.strict mz nz sz v g.rx
  rw [eq] at v
  have d : Reduces O (δ (k h*z)⁻¹/(k h*z)⁻¹)
      (((q:ResidueField O)-1)*putConstant g.co x) := by
    rw [show δ (k h*z)⁻¹/(k h*z)⁻¹= -(δ (k h)/k h)-δ z/z by
      rw [Derivation.leibniz_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      field_simp;ring]
    convert g.rx.neg.sub v using 1
    ring
  refine ⟨q,p,?_,by rw [map_mul,map_neg,map_ratCast];exact v⟩
  obtain ⟨s,ps,l⟩ := g.base.strict mz' nz' iv d g.rx
  have z := mul_right_cancel₀ g.nx l
  have y : q-1= -s := by exact_mod_cast z
  linarith
theorem orderOne_of_ratio {z u : K} (nz : z≠0) (s : orderOne h O z) (m : u/z∈O) :
    orderOne h O u := by
  unfold orderOne
  convert O.toSubring.mul_mem s m using 1
  field_simp <;> ring

theorem lead_choice {u v : K} (n : ¬(orderOne h O u ∧ orderOne h O v)) :
    ∃ z : K, (z=u ∨ z=v) ∧ ¬orderOne h O z ∧ u/z∈O ∧ v/z∈O := by
  by_cases a : u=0
  · have m : orderOne h O u := by unfold orderOne;rw [a,mul_zero];exact O.zero_mem
    have w : ¬orderOne h O v := fun h=>n ⟨m,h⟩
    exact ⟨v,.inr rfl,w,by rw [a,zero_div];exact O.zero_mem,
      by rw [div_self (leading_bad h O w).1];exact O.one_mem⟩
  by_cases b : v=0
  · have m : orderOne h O v := by unfold orderOne;rw [b,mul_zero];exact O.zero_mem
    exact ⟨u,.inl rfl,fun h=>n ⟨h,m⟩,by rw [div_self a];exact O.one_mem,
      by rw [b,zero_div];exact O.zero_mem⟩
  rcases O.mem_or_inv_mem (u/v) with r|r
  · exact ⟨v,.inr rfl,fun j=>n ⟨orderOne_of_ratio b j r,j⟩,r,by rw [div_self b];exact O.one_mem⟩
  · rw [inv_div] at r
    exact ⟨u,.inl rfl,fun j=>n ⟨j,orderOne_of_ratio a j r⟩,by rw [div_self a];exact O.one_mem,r⟩

theorem Tangent.overOne (g : Tangent h O w x t)
    (n : ¬(orderOne h O (X h-c x) ∧ orderOne h O (torque h/k h-c t)))
    (j : ℂ) (scale : x=j*w) :
    ∃ (a : Position h O w x t) (q : ℚ), a.θ=0 ∧ a.S=0 ∧ a.d=q*j ∧
    0<q ∧ q<1 ∧ (a.U≠0 ∨ a.T≠0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mt := div_mem (torsion_mem h) mk
  have sx := g.rx.sub (g.co.specialize x)
  have st := g.rt.sub (g.co.specialize t)
  rw [sub_self] at sx st
  obtain ⟨z,f,bz,bx,bt⟩ := lead_choice n
  have mz : z∈intrinsic h := by
    rcases f with rfl|rfl
    · exact sub_mem mx ((intrinsic h).algebraMap_mem x)
    · exact sub_mem mt ((intrinsic h).algebraMap_mem t)
  have sz : Reduces O z 0 := by rcases f with rfl|rfl;exact sx;exact st
  obtain ⟨nz,iv⟩ := leading_bad h O bz
  obtain ⟨q,pos,bd,dv⟩ := g.leading_slope mz sz bz
  obtain ⟨Λ⟩ := projection g.base g.rx g.nx
  let p : Probe h O := ⟨g.co,g.base.tng.2.2.1,Λ,z⁻¹,inv_mem mz,(q:ℂ)*x⟩
  have pp : p.M=z⁻¹ := rfl
  have gd := p.fraction pp nz sz (by rw [neg_mul] at dv;exact dv)
  have z0 : Reduces O (p.M/k h) 0 := by
    rw [pp]
    convert iv using 1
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
