import WidthIdAU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {W P T Z N A : K} {a b Zr X Y : ResidueField O}

theorem width (co : ConstantsIn O) (g : Tangent69 h O η)
    (de : δ η= -P) (dt : η*δ T=(2-P)*T) (dz : η*δ Z=Z*(N-P))
    (ds : δ A=0)
    (e : T*(δ W+W^2+A)=algebraMap ℂ K s+η*(Z-algebraMap ℂ K s*W))
    (wp : Wave O η P (-2) (-2) X)
    (wy : Wave O η (η*δ P) 0 0 Y)
    (ra : Reduces O A (a*b))
    (rw : Reduces O W w) (rz : Reduces O Z Zr) (rn : Reduces O N n)
    (rt : Reduces O T t) (nt : t≠0)
    (ez : putConstant co s*t=4*n*Zr)
    (mp : P∈intrinsic h) (mw : W∈intrinsic h)
    (mt : T∈intrinsic h) (mz : Z∈intrinsic h) (mn : N∈intrinsic h)
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 (a*b) 0) :
    let S := algebraMap ℂ K s
    let σ := putConstant co s
    Wave O η (δ W) (S/T-W^2-A) (σ/t-w^2-a*b) ((Zr-σ*w)/t) ∧
    Wave O η (η*δ (δ W)) (-4*S/T) (-4*σ/t) (X*σ/t+σ/4+2*w*(w^2+a*b)) ∧
    Wave O η (η^2*δ (δ (δ W))) (24*S/T) (24*σ/t) ((Y-14*X)*σ/t) := by
  intro S σ
  letI : CharZero (ResidueField O) := co.characteristic
  let B := offset η P W T S N Z
  have ns := rt.nonzero nt
  have rs : Reduces O S σ := co.specialize s
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have st := rs.div rt nt
  obtain ⟨e1,e2,e3⟩ := identityW η P W T S A N Z ns e de dt
    (Derivation.map_algebraMap δ s) ds dz
  have w1 : Wave O η (δ W) (S/T-W^2-A) (σ/t-w^2-a*b) ((Zr-σ*w)/t) := by
    refine Wave.make g.tiny g.ne ((st.sub (rw.pow 2)).sub ra) ?_
    rw [e1,mul_div_cancel_left₀ _ g.ne]
    exact (rz.sub (rs.mul rw)).div rt nt
  have d := (((rn.sub wp.term).sub two).mul rz).add (((two.mul rs).mul rw))
  have rb : Reduces O B (σ/4+2*w*(w^2+a*b)) := by
    convert ((d.sub (((rs.mul g.tiny).mul w1.term))).div rt nt).sub
      ((two.mul rw).mul w1.term) using 1
    change σ*t=4*n*Zr at ez
    field_simp
    linear_combination ez
  have mb : B∈intrinsic h := by
    have ms := (intrinsic h).algebraMap_mem s
    have m2 : (2:K)∈intrinsic h := ofNat_mem _ 2
    have md := intrinsic_stable h _ mw
    exact sub_mem (div_mem (sub_mem (add_mem (mul_mem (sub_mem (sub_mem mn mp) m2) mz)
      (mul_mem (mul_mem m2 ms) mw)) (mul_mem (mul_mem ms g.inside) md)) mt)
      (mul_mem (mul_mem m2 mw) md)
  have db : Pair74 h O η 1 (σ/4+2*w*(w^2+a*b)) 0 := by
    have d := (dw.fixed dw).add dA
    rw [zero_add,←sq] at d
    have a' := (Pair74.cst (h:=h) (η:=η) co (s/4)).add
      (((CubicI.pn h O η 2).fixed dw).fixed d)
    simpa only [map_div₀,map_ofNat,zero_add,Nat.cast_ofNat] using a'
  have db' := replace2g g db mb (by rw [one_mul];exact rb)
  rw [one_mul] at db'
  refine ⟨w1,Wave.make g.tiny g.ne ((four.neg.mul rs).div rt nt) ?_,?_⟩
  · rw [e2]
    convert (wp.slope.mul st).add rb using 1
    · change (((P-2)*(S/T)+η*B)- -4*S/T)/η = _
      field_simp [g.ne]
      ring
    · ring
  · have c := Wave.nat O η
    have wf : Wave O η (η*δ P+2*P^2-6*P+4) 24 24 (Y-14*X) := by
      convert ((wy.add ((c 2).mul (wp.pow 2))).sub ((c 6).mul wp)).add (c 4)
        using 1 <;> norm_num <;> ring
    refine Wave.make g.tiny g.ne ((wf.base.mul rs).div rt nt) ?_
    rw [e3]
    convert (wf.slope.mul st).add db' using 1
    · change (((η*δ P+2*P^2-6*P+4)*(S/T)+η*(η*δ B))-24*S/T)/η = _
      field_simp [g.ne]
      ring
    · ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
