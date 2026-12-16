import Tick2k
import Common2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 210000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η P x y R z β : K}
variable {p w t X₀ Y₀ B₀ : ResidueField O} {s : ℂ}

theorem dynamics2k (r : Remaining) (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : η*X h=1) (de : δ η= -P)
    (hw : Reduces O (W h) w) (iw : δ (W h) ∈ O)
    (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (mp : P∈intrinsic h) (rp : Reduces O P p)
    (dp : Pair74 h O η 1 p (-p*(p+2)))
    (mz : z∈intrinsic h)
    (ex : x=η*δ P-v2k P) (ey : y=P+z⁻¹*η*δ z-(P+2))
    (eb : β=algebraMap ℂ K s*(η*k h^2)*z⁻¹-4*(P+2))
    (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (rX : Reduces O (R*x) X₀) (rY : Reduces O (R*y) Y₀)
    (rB : Reduces O (R*β) B₀) (rE : Reduces O (R*η) 0)
    (good : Correct2k h O η R p t w (putConstant co s/t^2)
      (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s)
      X₀ Y₀ B₀ 0) :
    Dynamics2k h O η R P (η*k h^2) (W h) (algebraMap ℂ K s/(η*k h^2)^2)
      (algebraMap ℂ K ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)) x y β (η*δ x) (η*δ y) (η*δ (η*δ y))
      (δ (W h)) p t w (putConstant co s/t^2)
      (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s)
      X₀ Y₀ B₀ := by
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk2 : η*δ (k h) = k h := by
    unfold X at hx
    rw [←mul_div_assoc] at hx
    exact (div_eq_one_iff_eq nk).mp hx
  let T := η*k h^2
  let A := algebraMap ℂ K s/T^2
  have mt : T∈intrinsic h := mul_mem g.inside (pow_mem mk 2)
  have dT : η*δ T=(2-P)*T := by
    unfold T
    simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*mk2
  have dA : η*δ A=2*(P-2)*A := by
    have nt2 := pow_ne_zero 2 (ht.nonzero nt)
    have e : A*T^2 = algebraMap ℂ K s := div_mul_cancel₀ _ nt2
    have v := congrArg δ e
    rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_algebraMap] at v
    simp only [smul_eq_mul,nsmul_eq_mul] at v
    norm_num at v
    apply mul_left_cancel₀ (show T^2≠0 from nt2)
    linear_combination η*v-2*A*T*dT
  refine ⟨co,g,⟨mp,?_⟩,⟨mt,dT⟩,⟨lo (first_coords h).2.1,rfl⟩,
    ⟨div_mem ((intrinsic h).algebraMap_mem s) (pow_mem mt 2),dA⟩,
    ⟨(intrinsic h).algebraMap_mem _,by rw [Derivation.map_algebraMap,mul_zero]⟩,⟨mx,rfl⟩,⟨my,rfl⟩,
    ⟨?_,?_⟩,⟨g.inside,by rw [de,mul_comm]⟩,⟨mul_mem g.inside (intrinsic_stable h _ my),rfl⟩,rp,ht,hw,
    (co.specialize s).div (ht.pow 2) (pow_ne_zero 2 nt),?_,rX,rY,rB,rE,iw,dp,good⟩
  · rw [ex,v2k];ring
  · rw [eb]
    exact sub_mem (mul_mem (mul_mem ((intrinsic h).algebraMap_mem _) mt) (inv_mem mz))
      (mul_mem (natCast_mem _ 4) (add_mem mp (natCast_mem _ 2)))
  · rw [ex,ey,eb,v2k]
    have u2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
    have u4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
    simp only [sq,map_sub,map_add,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,
      de,u2,u4,Derivation.map_algebraMap,δ.map_natCast,zero_mul,mul_zero,zero_add,add_zero]
    linear_combination 2*(algebraMap ℂ K s)*η*k h*z⁻¹*mk2
  · have e := co.specialize ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)
    simpa only [map_div₀,map_mul,map_sub,map_ofNat] using e

end QSR.Integration.Ord.AxisField.Lower
