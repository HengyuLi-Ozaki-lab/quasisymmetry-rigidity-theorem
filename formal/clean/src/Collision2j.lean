import Balance2j
import DescendP2j
import DescendH2j
import DescendG2j
import Rates2j
import Rows2jO
import Shift2jO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 210000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η P x y : K}
variable {p w t z : ResidueField O} {s : ℂ}

theorem collision2j (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hx : η*X h=1) (hw : Reduces O (W h) w) (hu : U h∈O)
    (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (dt : Pair74 h O η 1 t (t*(2-p)))
    (hp : P=η^2*δ (X h)) (mp : P∈intrinsic h) (rp : Reduces O P p) (np : p≠ -2)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2)))
    (sq : s^2= -4*(m.a:ℂ)^2) (ns : putConstant co s≠0)
    (mz : z2g h s∈intrinsic h) (rz : Reduces O (z2g h s) z) (nz : z≠0)
    (ex : x=η*δ P-v2j P) (ey : y=P+(z2g h s)⁻¹*η*δ (z2g h s)-2*(P+2))
    (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0)
    (sb : Reduces O (algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-8*(P+2)) 0)
    (eq0 : putConstant co s*t-8*(p+2)*z=0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ne := g.ne
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq₁ : (algebraMap ℂ K s)^2+4*(realInclusion m.a)^2=0 := by
    change (algebraMap ℂ K s)^2+4*(algebraMap ℂ K (m.a:ℂ))^2=0
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  have sq₀ : (putConstant co s)^2+4*(putConstant co (m.a:ℂ))^2=0 := by
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  have zne := rz.nonzero nz
  have de : δ η= -P := by
    have d := congrArg δ hx
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at d
    rw [hp]
    linear_combination η*d-δ η*hx
  obtain ⟨dw,tP,tH,tG⟩ := balance2j r rows co st g hx (as_member hw) hu ht nt sq mz
    (as_member rz) zne hp de ex ey
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have dw₁ : Pair74 h O η 1 w 0 := by
    exact ⟨_,lo (first_coords h).2.1,by rw [one_mul];exact hw,
      by rw [one_mul];exact smulW1f g.tiny dw⟩
  obtain ⟨ρ,X₀,Y₀,B₀,E₀,nρ,sρ,rX,rY,rB,rE,live⟩ := dominant2j g sx sy sb
  have c (d : K) : ρ*(ρ⁻¹*d)=d := by rw [←mul_assoc,mul_inv_cancel₀ nρ,one_mul]
  have eq : algebraMap ℂ K s*(η*k h^2) -
      (8*(P+2)+ρ*(ρ⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-8*(P+2))))*z2g h s=0 := by
    rw [c]
    field_simp
    <;> ring
  obtain ⟨DX,rdx,dx⟩ := scaledPair2j g mx rX
  obtain ⟨DY,rdy,dy⟩ := scaledPair2j g my rY
  obtain ⟨DDY,rddy,ddy⟩ := scaledPair2j g (mul_mem g.inside (intrinsic_stable h _ my)) rdy
  have db := shiftB2jO co g hx zne mz hp mp rp
    (show Reduces O (ρ⁻¹*(η*δ P-(-2*(P+1)*(P+2)))) X₀ by rw [ex] at rX; exact rX)
    (show Reduces O (ρ⁻¹*(P+(z2g h s)⁻¹*η*δ (z2g h s)-2*(P+2))) Y₀ by
      rw [ey] at rY; exact rY)
    rB (by rw [ey] at sy; exact sy)
  have dE : Pair74 h O η ρ⁻¹ E₀ (-p*E₀) := by
    refine ⟨η,g.inside,rE,?_⟩
    rw [de,mul_comm]
    exact rp.neg.mul rE
  obtain ⟨dA,dJ⟩ := ratesAJ2j (s:=s) co r nt dt
  have ra (v : ℝ) : Reduces O (realInclusion v) (putConstant co (v:ℂ)) := co.specialize _
  have hA : putConstant co s/t^2*t^2-putConstant co s=0 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 nt),sub_self]
  have hJ : putConstant co (m.a:ℂ)*(7*putConstant co (m.lam:ℂ)-2*putConstant co (r.K₀:ℂ))/
      putConstant co s*putConstant co s-putConstant co (m.a:ℂ)*
      (7*putConstant co (m.lam:ℂ)-2*putConstant co (r.K₀:ℂ))=0 := by
    rw [div_mul_cancel₀ _ ns,sub_self]
  apply live
  refine killRows2jO co g nt np dp (by rwa [mul_comm] at dt) dw₁ dA dJ dx dy ddy db dE ?_ ?_ ?_
  · apply descendP2j co ne nρ (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tP
  · apply descendH2j co ne nρ (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tH
  · apply descendG2j co ne nρ (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tG

end QSR.Integration.Ord.AxisField.Lower
