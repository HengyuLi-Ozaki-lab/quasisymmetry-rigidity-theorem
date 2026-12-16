import Response2k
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

noncomputable def Unit2k (h : Ready u m) (O : ValuationSubring K) (η x y β : K)
    (p t w A J : ResidueField O) : Prop :=
  ∃ (X₀ Y₀ B₀ : ResidueField O), Reduces O (η⁻¹*x) X₀ ∧ Reduces O (η⁻¹*y) Y₀ ∧
    Reduces O (η⁻¹*β) B₀ ∧ Correct2k h O η η⁻¹ p t w A J X₀ Y₀ B₀ 1

theorem unit2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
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
    (bound : ∃ (X₀ Y₀ B₀ : ResidueField O), Reduces O (η⁻¹*x) X₀ ∧ Reduces O (η⁻¹*y) Y₀ ∧
      Reduces O (η⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))) B₀)
    (eq0 : putConstant co s*t-4*(p+2)*z=0) :
    Unit2k h O η x y (algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))
      p t w (putConstant co s/t^2) (putConstant co (m.a:ℂ)*
        (3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s) := by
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
  obtain ⟨dw,tP,tH,tG⟩ := balance2k r rows co st g hx (as_member hw) hu ht nt sq mz
    (as_member rz) zne hp de ex ey
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have dw₁ : Pair74 h O η 1 w 0 := by
    exact ⟨_,lo (first_coords h).2.1,by rw [one_mul];exact hw,
      by rw [one_mul];exact smulW1f g.tiny dw⟩
  obtain ⟨X₀,Y₀,B₀,rX,rY,rB⟩ := bound
  have rE : Reduces O (η⁻¹*η) 1 := by rw [inv_mul_cancel₀ ne];exact Reduces.one O
  have sη := g.tiny
  have c (d : K) : η*(η⁻¹*d)=d := by rw [←mul_assoc,mul_inv_cancel₀ ne,one_mul]
  have eq : algebraMap ℂ K s*(η*k h^2) -
      (4*(P+2)+η*(η⁻¹*(algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2))))*z2g h s=0 := by
    rw [c]
    field_simp
    <;> ring
  obtain ⟨DX,rdx,dx⟩ := scaledPair2j g mx rX
  obtain ⟨DY,rdy,dy⟩ := scaledPair2j g my rY
  obtain ⟨DDY,rddy,ddy⟩ := scaledPair2j g (mul_mem g.inside (intrinsic_stable h _ my)) rdy
  have db := shiftB2k co g hx zne mz hp mp rp
    (show Reduces O (η⁻¹*(η*δ P-(-P*(P+2)))) X₀ by rw [ex] at rX; exact rX)
    (show Reduces O (η⁻¹*(P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2))) Y₀ by
      rw [ey] at rY; exact rY)
    rB (by rw [ey] at sy; exact sy)
  have dE : Pair74 h O η η⁻¹ 1 (-p*1) := by
    refine ⟨η,g.inside,rE,?_⟩
    rw [de,mul_comm]
    exact rp.neg.mul rE
  obtain ⟨dA,dJ⟩ := ratesAJ2k (s:=s) co r nt dt
  have ra (v : ℝ) : Reduces O (realInclusion v) (putConstant co (v:ℂ)) := co.specialize _
  have hA : putConstant co s/t^2*t^2-putConstant co s=0 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 nt),sub_self]
  have hJ : putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/
      putConstant co s*putConstant co s-putConstant co (m.a:ℂ)*
      (3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))=0 := by
    rw [div_mul_cancel₀ _ ns,sub_self]
  refine ⟨X₀,Y₀,B₀,rX,rY,rB,?_⟩
  have f := deriveRows2k co g nt np dp (by rwa [mul_comm] at dt) dw₁ dA dJ dx dy ddy db dE
  suffices b : DY=dy2k p t w (putConstant co s/t^2) X₀ Y₀ B₀ 1 ∧
      DX=dx2k p t w (putConstant co s/t^2) X₀ Y₀ B₀ 1 ∧
      obs2k p t w (putConstant co s/t^2) (putConstant co (m.a:ℂ)*
        (3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s) X₀ Y₀ B₀ 1=0 ∧
      rOne2k p t w (putConstant co s/t^2) (putConstant co (m.a:ℂ)*
        (3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s) X₀ Y₀ B₀ 1=0 by
    rw [b.1] at dy
    rw [b.2.1] at dx
    exact solve2k co g np dp dx dy db dE b.2.2.1 b.2.2.2
  apply f
  · apply descendP2k co ne ne (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sη rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tP
  · apply descendH2k co ne ne (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sη rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tH
  · apply descendG2k co ne ne (c η).symm sq₁ eq
      (ra m.a) (ra m.b) (ra m.lam) hw ht (ra r.K₀) (ra (r.p₂ 0)) (ra (r.p₂ 1))
      (ra (r.p₂ 2)) rp (co.specialize s) rz sη rX rY rB rE rdx rdy rddy ns nt na nz sq₀ eq0 hA hJ
    simpa only [c] using tG

end QSR.Integration.Ord.AxisField.Lower
