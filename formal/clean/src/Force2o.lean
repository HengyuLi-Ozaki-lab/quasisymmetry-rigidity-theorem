import Forcing2o
import Width2l
import Dynamics2l
import Balance2l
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

theorem force2o (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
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
    (eq0 : putConstant co s*t-4*(p+2)*z=0)
    {X₀ Y₀ B₀ : ResidueField O}
    (rX : Reduces O (η⁻¹*x) X₀) (rY : Reduces O (η⁻¹*y) Y₀)
    (rB : Reduces O (η⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))) B₀)
    (good : Correct2k h O η η⁻¹ p t w (putConstant co s/t^2)
      (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s)
      X₀ Y₀ B₀ 1) :
    Forcing2o h r O co s η p t w X₀ Y₀ B₀ := by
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
  obtain ⟨dw,tP,tH,tG⟩ := balance2l r rows co st g hx (as_member hw) hu ht nt sq mz
    (as_member rz) zne hp de ex ey
  have c (d : K) : η*(η⁻¹*d)=d := by rw [←mul_assoc,mul_inv_cancel₀ ne,one_mul]
  have eq : algebraMap ℂ K s*(η*k h^2) -
      (4*(P+2)+η*(η⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))))*z2g h s=0 := by
    rw [c]
    field_simp
    <;> ring
  have rE : Reduces O (η⁻¹*η) 1 := by rw [inv_mul_cancel₀ ne];exact Reduces.one O
  have de₀ : Reduces O (δ η) (-p) := by rw [de];exact rp.neg
  obtain ⟨rw1,rw2,rw3⟩ := width2l co g hx de₀ hw ht nt (as_member rz) dp dt
  have pw : Pair74 h O η 1 w 0 := by
    have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact ⟨_,lo (first_coords h).2.1,by rw [one_mul];exact hw,by rw [one_mul];exact smulW1f g.tiny dw⟩
  have d := dynamics2l r co g hx de hw dw ht nt mp rp dp mz ex ey rfl mx my rX rY rB rE good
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
  have hdy := ddy2l_spec co g dp (by rw [mul_comm];exact dt) pw (ratesAJ2k (s:=s) co r nt dt).1 good ddy
  rw [hdy] at rddy
  have uz : putConstant co s*t/(4*(p+2))=z := by
    have n2 : p+2≠0 := fun q => np (eq_neg_of_add_eq_zero_left q)
    rw [div_eq_iff (mul_ne_zero (show (4:ResidueField O)≠0 by norm_num) n2)]
    linear_combination eq0
  unfold Forcing2o
  dsimp only
  rw [uz]
  subst x y P
  apply projection2o d rw1 (inv_mul_cancel₀ ne)
  · apply descendP2l co ne sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz g.tiny rX rY rB rdx rdy rddy rw1 rw2 rw3 ns nt na nz
    simpa only [c] using tP
  · apply descendH2l co ne sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz g.tiny rX rY rB rdx rdy rddy rw1 rw2 rw3 ns nt na nz
    simpa only [c] using tH
  · apply descendG2l co ne sq₁ eq hA hJ
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz g.tiny rX rY rB rdx rdy rddy rw1 rw2 rw3 ns nt na nz
    simpa only [c] using tG

end QSR.Integration.Ord.AxisField.Lower
