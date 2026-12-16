import Finite0x
import Flow0ag
import FinalTG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

theorem shearRate (h : Ready u m) :
    δ (mass h)=2*X h*mass h-P h+realInclusion m.a*(realInclusion m.lam-2*torque h) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have l : δ (W h)+q68 h+W h^2=
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [dm,P_expand]
  unfold U₀
  field_simp at l ⊢
  apply mul_right_cancel₀ (pow_ne_zero 4 nk)
  linear_combination l

theorem conicRate (h : Ready u m) :
    2*mass h*δ (mass h)=P h*δ (U₀ h)+U₀ h*(δ (P h)-2*q68 h*δ (U₀ h)) := by
  have z : K₀ h=P h*U₀ h-q68 h*U₀ h^2 := by
    unfold K₀
    rw [conic]
    ring
  rw [←dK,z,map_sub,Derivation.leibniz,Derivation.leibniz δ (q68 h),
    qzero,sq,Derivation.leibniz δ (U₀ h)]
  simp only [smul_eq_mul]
  ring

theorem unit_rates (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (ik : Reduces O (k h) κ) (ne : κ≠0)
    (ip : P h∈O) : δ (mass h)∈O ∧ δ (P h)∈O := by
  have iy := mass_mem_of_regular co (as_member ik) ip
  obtain ⟨ix,it,du⟩ := CommonTG.atUnit r rows closed rank co ik ne iy
  have a : realInclusion m.a∈O := co _
  have l : realInclusion m.lam∈O := co _
  have two : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  have dy : δ (mass h)∈O := by
    rw [shearRate]
    exact O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem two ix) iy) ip) (O.toSubring.mul_mem a
      (O.toSubring.sub_mem l (O.toSubring.mul_mem two it)))
  refine ⟨dy,?_⟩
  have nz : U₀ h≠0 := pow_ne_zero 2 (ik.nonzero ne)
  have inv : (U₀ h)⁻¹∈O := by
    unfold U₀
    rw [←inv_pow]
    exact O.pow_mem (as_member (ik.inv ne)) 2
  have num := O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem two iy) dy)
    (O.toSubring.mul_mem ip du)
  have out := O.toSubring.add_mem (O.toSubring.mul_mem inv num)
    (O.toSubring.mul_mem (O.toSubring.mul_mem two (c_mem h co)) du)
  change (U₀ h)⁻¹*(2*mass h*δ (mass h)-P h*δ (U₀ h))+2*q68 h*δ (U₀ h)∈O at out
  rwa [conicRate,add_sub_cancel_left,inv_mul_cancel_left₀ nz,sub_add_cancel] at out

theorem small_rates (g : Cone0ag.Flow h O f y) (ip : Reduces O (P h) π) :
    y≠0 ∧ Reduces O (U₀ h*δ (P h)) 0 ∧ Reduces O (δ (mass h)) (π*f/(2*y)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have su : Reduces O (U₀ h) 0 := by
    simpa only [zero_pow (by decide : 2≠0)] using g.hk.pow 2
  have dp : Reduces O (U₀ h*δ (P h)) 0 := g.still _ (P_mem h) (as_member ip)
  have q := c_mem h g.co
  have nz : y≠0 := by
    have v := ((ip.mul su).sub (smulW1f su (O.toSubring.mul_mem q (as_member su)))).sub
      ((g.co.specialize (m.a:ℂ)).pow 2)
    rw [mul_zero,sub_zero] at v
    have sy : y^2=0-putConstant g.co (m.a:ℂ)^2 := by
      apply (g.my.pow 2).unique
      rw [conic,sq (U₀ h),←mul_assoc (q68 h),mul_comm (q68 h*U₀ h)]
      exact v
    have nn : y^2≠0 := by
      rw [sy,zero_sub]
      exact neg_ne_zero.mpr (pow_ne_zero 2 ((map_ne_zero (putConstant g.co)).mpr
        (Complex.ofReal_ne_zero.mpr m.a_ne)))
    exact fun z => nn (by rw [z,zero_pow (by decide : 2≠0)])
  refine ⟨nz,dp,?_⟩
  have lo := smulW1f su (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member two) q)
    (as_member g.df))
  have z := (ip.mul g.df).add (dp.sub lo)
  rw [sub_zero,add_zero] at z
  have dz : Reduces O (2*mass h*δ (mass h)) (π*f) := by
    rw [conicRate,mul_sub]
    exact z
  have n := mul_ne_zero (two_ne_zero : (2:ResidueField O)≠0) nz
  simpa only [mul_div_cancel_left₀ _ ((two.mul g.my).nonzero n)] using dz.div (two.mul g.my) n


theorem mass_regular (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O) :
    δ (mass h)∈O := by
  obtain ⟨κ,k0⟩ : ∃ κ, Reduces O (k h) κ := ⟨_,Reduces.self (⟨_,ik⟩:O)⟩
  by_cases nk : κ≠0
  · exact (unit_rates r rows closed rank co k0 nk ip).1
  rw [not_ne_iff.mp nk] at k0
  obtain ⟨_,gen⟩ := generator h closed
  have iy := mass_mem_of_regular co ik ip
  have g := Cone0ag.of_regular gen rank co k0
    (Reduces.self (⟨_,iu⟩:O)) (Reduces.self (⟨_,iy⟩:O))
  exact as_member (small_rates g (Reduces.self (⟨_,ip⟩:O))).2.2

end QSR.Integration.Ord.AxisField.Lower.Finite0an
