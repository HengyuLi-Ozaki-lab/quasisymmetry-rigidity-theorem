import Support2v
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

noncomputable def nu2v (h : Ready u m) (r : Remaining) (s : ℂ) (j : ℕ) : K :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  let β := S*T*(z2g h s)⁻¹-4*(P+2)
  if j>27 then 0 else
  if j=0 then η else
  if j=1 then P+2 else
  if j=2 then T else
  if j=3 then S/2 else
  if j=4 then z2g h s else
  if j=5 then η⁻¹*x else
  if j=6 then η⁻¹*y else
  if j=7 then δ x else
  if j=8 then δ y else
  if j=9 then δ (η*δ y) else
  if j=10 then W h else
  if j=11 then realInclusion m.a / (S/2) else
  if 12 ≤ j ∧ j ≤ 25 then symbolW0q h r (j-9) else
  if j=27 then η⁻¹*β else 0

theorem half2v (sq : s^2 = -4*(m.a:ℂ)^2) :
    let S := algebraMap ℂ K s
    S/2 ≠ 0 ∧ (realInclusion m.a/(S/2))^2 = -1 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have ns : s ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : (2:ℕ) ≠ 0)] at sq
    exact mul_ne_zero (by norm_num : (-4:ℂ) ≠ 0) (pow_ne_zero 2 na) sq.symm
  have nz := (map_ne_zero (algebraMap ℂ K)).mpr ns
  have hs := congrArg (algebraMap ℂ K) sq
  rw [map_pow,map_mul,map_neg,map_ofNat,map_pow] at hs
  refine ⟨div_ne_zero nz (by norm_num),?_⟩
  change (algebraMap ℂ K (m.a:ℂ) / (algebraMap ℂ K s/2))^2 = -1
  field_simp
  linear_combination hs

theorem actual2v (r : Remaining) (g : Tangent69 h O (X h)⁻¹) (hw : Reduces O (W h) w)
    (face : FaceW2 h O co v t p c q e) (data : Null2g h O co s v t p q Q n b M)
    (integ : Integral2q h O s) : Env2v O (nu2v h r s) := by
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  let β := S*T*(z2g h s)⁻¹-4*(P+2)
  let θ := 4*(P+2)+η*(η⁻¹*β)
  obtain ⟨xi,yi,bi,dx,dy,ddy,_,it',_,it,nt,nz,eq⟩ := integ
  obtain ⟨na,ii⟩ := half2v data.sq
  have ma : S/2 ∈ O := by simpa only [map_div₀,map_ofNat] using co (s/2)
  have ia : (S/2)⁻¹ ∈ O := by simpa only [map_inv₀,map_div₀,map_ofNat] using co ((s/2)⁻¹)
  have mi : realInclusion m.a/(S/2) ∈ O := by rw [div_eq_mul_inv];exact O.toSubring.mul_mem (co _) ia
  have mz : z2g h s ∈ O := by
    rw [eq,div_eq_mul_inv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (co _) (as_member face.speed)) it'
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
    · exact bi
  · unfold nu2v
    dsimp only
    rw [if_pos (show j>27 by omega)]
    exact O.zero_mem

end QSR.Integration.Ord.AxisField.Lower
