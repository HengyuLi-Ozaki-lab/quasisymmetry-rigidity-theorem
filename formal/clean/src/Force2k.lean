import Response2k
import Dynamics2k
import StrongBalance2k
import GlueP2k
import GlueH2k
import GlueG2k
import Finish2k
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

theorem force2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hx : η*X h=1) (hw : Reduces O (W h) w) (hu : U h∈O)
    (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (dt : Pair74 h O η 1 t (t*(2-p)))
    (hp : P=η^2*δ (X h)) (mp : P∈intrinsic h) (rp : Reduces O P p) (np : p≠ -2)
    (dp : Pair74 h O η 1 p (-p*(p+2)))
    (sq : s^2= -4*(m.a:ℂ)^2) (ns : putConstant co s≠0)
    (mz : z2g h s∈intrinsic h) (rz : Reduces O (z2g h s) z) (nz : z≠0)
    (ex : x=η*δ P-v2k P) (ey : y=P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2))
    (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0)
    (sb : Reduces O (algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)) 0)
    (eq0 : putConstant co s*t-4*(p+2)*z=0) :
    ∃ (X₀ Y₀ B₀ : ResidueField O), Reduces O (η⁻¹*x) X₀ ∧ Reduces O (η⁻¹*y) Y₀ ∧
      Reduces O (η⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))) B₀ := by
  obtain ⟨ρ,X₀,Y₀,B₀,E₀,nρ,sρ,rX,rY,rB,rE,live,good⟩ :=
    response2k r rows co st g hx hw hu ht nt dt hp mp rp np dp sq ns mz rz nz ex ey mx my sx sy sb eq0
  by_cases e : E₀≠0
  · have res {d : K} {D : ResidueField O} (a : Reduces O (ρ⁻¹*d) D) :
        Reduces O (η⁻¹*d) (D/E₀) := by
      have v := a.div rE e
      rw [mul_div_mul_left _ _ (inv_ne_zero nρ)] at v
      rwa [←div_eq_inv_mul]
    exact ⟨_,_,_,res rX,res rY,res rB⟩
  have e0 := not_ne_iff.mp e
  have hne := live.resolve_left e
  subst E₀
  exfalso
  letI : CharZero (ResidueField O) := co.characteristic
  have ne := g.ne
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq₁ : (algebraMap ℂ K s)^2+4*(realInclusion m.a)^2=0 := by
    change (algebraMap ℂ K s)^2+4*(algebraMap ℂ K (m.a:ℂ))^2=0
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  have zne := rz.nonzero nz
  have de : δ η= -P := by
    have d := congrArg δ hx
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at d
    rw [hp]
    linear_combination η*d-δ η*hx
  obtain ⟨dw,tP,tH,tG⟩ := strongBalance2k r rows co st g hx (as_member hw) hu ht nt sq mz
    (as_member rz) zne hp de ex ey
  have c (d : K) : ρ*(ρ⁻¹*d)=d := by rw [←mul_assoc,mul_inv_cancel₀ nρ,one_mul]
  have eq : algebraMap ℂ K s*(η*k h^2) -
      (4*(P+2)+ρ*(ρ⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))))*z2g h s=0 := by
    rw [c]
    field_simp
    <;> ring
  have d := dynamics2k r co g hx de hw dw ht nt mp rp dp mz ex ey rfl mx my rX rY rB rE good
  have rdx := d.dX.lift g rX good.dx
  have rdy := d.dY.lift g rY good.dy
  obtain ⟨DDY,rddy,ddy⟩ := scaledPair2j g (mul_mem g.inside (intrinsic_stable h _ my)) rdy
  have ra (v : ℝ) : Reduces O (realInclusion v) (putConstant co (v:ℂ)) := co.specialize _
  have hA : algebraMap ℂ K s/(η*k h^2)^2*(η*k h^2)^2-algebraMap ℂ K s=0 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (ht.nonzero nt)),sub_self]
  have hJ : algebraMap ℂ K ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)*algebraMap ℂ K s-
      realInclusion m.a*(3*realInclusion m.lam-realInclusion r.K₀)=0 := by
    rw [map_div₀,div_mul_cancel₀ _ ((co.specialize s).nonzero ns),map_mul,map_sub,map_mul,map_ofNat]
    exact sub_self _
  apply finish2k d np hne
  · apply glueP2k co ne nρ (c η).symm rE sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rdx rdy rddy d.rA d.rJ ns nt na nz
    simpa only [c] using tP
  · apply glueH2k co ne nρ (c η).symm rE sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rdx rdy rddy d.rA d.rJ ns nt na nz
    simpa only [c] using tH
  · apply glueG2k co ne nρ (c η).symm rE sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sρ rX rY rB rdx rdy rddy d.rA d.rJ ns nt na nz
    simpa only [c] using tG

end QSR.Integration.Ord.AxisField.Lower
