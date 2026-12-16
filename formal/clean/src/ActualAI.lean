import Jets2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def nuAI (h : Ready u m) (r : Remaining) (s : ℂ) (j : ℕ) : K :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  if j>27 then 0 else
  if j=0 then η else
  if j=1 then P+2 else
  if j=2 then T else
  if j=3 then S/2 else
  if j=4 then z2g h s else
  if j=5 then x else
  if j=6 then y else
  if j=7 then η*δ x else
  if j=8 then η*δ y else
  if j=9 then η*δ (η*δ y) else
  if j=10 then W h else
  if j=11 then realInclusion m.a / (S/2) else
  if 12 ≤ j ∧ j ≤ 25 then symbolW0q h r (j-9) else
  0

theorem actualAI (r : Remaining) (g : Tangent69 h O (X h)⁻¹) (hw : Reduces O (W h) w)
    (face : FaceW2 h O co v t p c q e) (data : Null2g h O co s v t p q Q n b M)
    (mz : z2g h s ∈ O) (memz : z2g h s ∈ intrinsic h) : Env2v O (nuAI h r s) := by
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P∈intrinsic h := mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have ip : P∈O := as_member face.curvature
  have nx : x∈intrinsic h := sub_mem (mul_mem g.inside (intrinsic_stable h _ mp))
    (mul_mem (neg_mem mp) (add_mem mp (ofNat_mem _ 2)))
  have ny : y∈intrinsic h := sub_mem
    (add_mem mp (mul_mem (mul_mem (inv_mem memz) g.inside) (intrinsic_stable h _ memz)))
    (add_mem mp (ofNat_mem _ 2))
  have xi : x∈O := O.toSubring.sub_mem (g.regular _ mp ip)
    (O.toSubring.mul_mem (O.toSubring.neg_mem ip) (O.toSubring.add_mem ip (ofNat_mem O.toSubring 2)))
  have yi : y∈O := O.toSubring.sub_mem (as_member data.rate) (O.toSubring.add_mem ip (ofNat_mem O.toSubring 2))
  have dx := g.regular _ nx xi
  have dy := g.regular _ ny yi
  have ddy := g.regular _ (mul_mem g.inside (intrinsic_stable h _ ny)) dy
  have nt := face.speed.nonzero face.nt
  have it := as_member (face.speed.inv face.nt)
  have nz := data.nonzero
  obtain ⟨na,ii⟩ := half2v data.sq
  have ma : S/2 ∈ O := by simpa only [map_div₀,map_ofNat] using co (s/2)
  have ia : (S/2)⁻¹ ∈ O := by simpa only [map_inv₀,map_div₀,map_ofNat] using co ((s/2)⁻¹)
  have mi : realInclusion m.a/(S/2) ∈ O := by rw [div_eq_mul_inv];exact O.toSubring.mul_mem (co _) ia
  have const (a : ℝ) : realInclusion a ∈ O := co _
  refine ⟨co,?_,nt,na,nz,it,ia,data.regular,ii⟩
  intro j
  by_cases hj : j ≤ 27
  · interval_cases j
    · exact as_member g.tiny
    · exact O.toSubring.add_mem (as_member face.curvature)
        (show (2:K) ∈ O by simpa only [map_ofNat] using co (2:ℂ))
    · exact as_member face.speed
    · exact ma
    · exact mz
    · exact xi
    · exact yi
    · exact dx
    · exact dy
    · exact ddy
    · exact as_member hw
    · exact mi
    · exact const m.b
    · exact const m.lam
    · exact const r.K₀
    · exact const (r.p₂ 0)
    · exact const (r.p₂ 1)
    · exact const (r.p₂ 2)
    · exact const (r.m₂ 0)
    · exact const (r.m₂ 1)
    · exact const (r.m₂ 2)
    · exact const (r.f₃ 0)
    · exact const (r.f₃ 1)
    · exact const (r.f₃ 2)
    · exact const (r.f₃ 3)
    · exact const r.n₂
    · exact O.zero_mem
    · exact O.zero_mem
  · unfold nuAI
    dsimp only
    rw [if_pos (show j>27 by omega)]
    exact O.zero_mem

end QSR.Integration.Ord.AxisField.Lower
