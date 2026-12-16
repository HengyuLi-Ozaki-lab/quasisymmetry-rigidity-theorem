import BandBJ
import GapBF
import AttachBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}

theorem elevate {ρ θ E : K} (c : Stage O (ρ^2) σ) (e : Band O σ ρ θ) (t : E/ρ∈O)
    (link : σ 9*E=η) : Tiny134 O (σ 9*(θ^2*ρ^9)) (η^4) := by
  have l := smulW1f e.sr (O.toSubring.mul_mem (O.pow_mem e.a 2)
    (O.toSubring.mul_mem c.frame.ic (O.pow_mem t 4)))
  rw [←link]
  unfold Tiny134
  convert l using 1
  field_simp [c.nz,e.nt,e.nr]
  <;> ring

theorem band_exists {ρ : K} (c : Stage O (ρ^2) σ)
    (mv : DeepMotion h O η σ) (g : Tangent69 h O η) (rb : OctBounds O (ρ^2) σ)
    (nr : ρ≠0) (sr : Reduces O ρ 0) (base : σ 10=ρ) (ra : Reduces O (σ 9/ρ^2) 0)
    (rz : Reduces O (σ 12/ρ^2) 0) (rU : Reduces O (2*coreBB σ/ρ) 1) :
    ∃ θ, Band O σ ρ θ := by
  classical
  letI : CharZero (ResidueField O) := c.co.characteristic
  have u : Reduces O ((2*coreBB σ-ρ)/ρ) 0 := by
    rw [sub_div,div_self nr]
    simpa only [sub_self] using rU.sub (Reduces.one O)
  have y : Reduces O ((σ 11+ρ^2)/ρ^2) 0 := by
    have h0 := (solve8 c mv g rb).2.1
    have h1 := c.frame.sound (show check wt 9 0 1 (subHW1j gap8Y shortY)=true by decide +kernel)
    rw [pow_zero,one_mul,pow_one,subHW1j_eval] at h1
    have h2 : Tiny134 O (ρ^2) (gap8Y.eval σ) := by
      rw [pow_succ' (ρ^2),mul_comm] at h0
      exact h0.drop (O.pow_mem (as_member c.frame.sr) _) (pow_ne_zero _ c.frame.nr)
    have h3 := h2.right140 h1
    rw [evalY,base] at h3
    have h4 := h3.cancel (CubicI.num O 3888) (by norm_num)
    have h5 : Reduces O ((σ 11+2*ρ*coreBB σ)/ρ^2) 0 := by
      have h6 := smulW1f rz (ofNat_mem O.toSubring 6)
      unfold Tiny134 at h4
      rw [add_div] at h4
      rw [div_mul_eq_mul_div,mul_comm _ (6:K)] at h6
      simpa only [add_sub_cancel_right,sub_self] using h4.sub h6
    have h7 : Reduces O ((2*ρ*coreBB σ-ρ^2)/ρ^2) 0 := by
      convert u using 1
      field_simp
      <;> ring
    convert h5.sub h7 using 1 <;> ring
  obtain ⟨θ,nt,a,s,m⟩ := choice O (σ 9/ρ^2) c.frame.nc
    {σ 12/ρ^2,(2*coreBB σ-ρ)/ρ,(σ 11+ρ^2)/ρ^2}
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  refine ⟨θ,nr,sr,nt,?_,base,a,s _ (by simp),s _ (by simp),s _ (by simp),m⟩
  rcases m with rfl|rfl|rfl|rfl
  · exact ra
  · exact rz
  · exact u
  · exact y

theorem source
    (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hz : Tiny134 O ((originE h s)^2) (shift h s))
    (rx : Reduces O (originX h/originE h s) (1/4)) :
    let τ := liftJet h s σ
    let ρ := originX h
    Stage O (ρ^2) τ ∧ DeepMotion h O (X h)⁻¹ τ ∧
    ∃ θ, Band O τ ρ θ ∧ Inputs O τ (θ^2*ρ^9) := by
  intro τ ρ
  letI : CharZero (ResidueField O) := co.characteristic
  have rv : Reduces O (ρ/originE h s) (1/4) := rx
  have nr : ρ≠0 := (div_ne_zero_iff.mp (rv.nonzero (by norm_num))).1
  have sr : Reduces O ρ 0 := by
    have z := rv.mul chart.redE
    rwa [div_mul_cancel₀ _ chart.nzE,mul_zero] at z
  have ry : Reduces O (originE h s/ρ) 4 := by
    have z := rv.inv (by norm_num)
    rw [inv_div] at z
    norm_num at z
    exact z
  have re : Reduces O (ρ/ρ) 1 := by rw [div_self nr];exact Reduces.one O
  have wh := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at wh
  have t1 := as_member (re.pow 2)
  have t2 := as_member (re.mul ry)
  have t3 := as_member (ry.pow 2)
  rw [div_pow] at t1 t3
  rw [div_mul_div_comm,←pow_two] at t2
  have aa := Reduces.mul ha (ry.pow 2)
  have zz := Reduces.mul hz (ry.pow 2)
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ chart.nzE),zero_mul] at aa zz
  obtain ⟨st,mv,rb⟩ := a.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,nr,sr⟩ (pow_ne_zero _ nr) wh t1 t2 t3 (as_member zz) (as_member aa)
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  have law := a.law
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=originA h s/(S*T) := rfl
  have a12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have a14 : τ 14=T := law.ext.temp
  have img : coreBB τ=originE h s/8 := by
    change τ 2*τ 0*τ 14*((z2g h s)⁻¹/4)=S*T*(z2g h s)⁻¹/8
    rw [a14,←sg];ring
  have rc : Reduces O (2*coreBB τ/ρ) 1 := by
    rw [img,show 2*(originE h s/8)/ρ=originE h s/ρ/4 by ring]
    have e := ry.div (CubicI.num O 4) (by norm_num)
    norm_num at e
    exact e
  have ra : Reduces O (τ 9/ρ^2) 0 := by
    have e := aa.div ((co.specialize s).mul face.speed) (mul_ne_zero hs face.nt)
    rw [a9,div_right_comm]
    rwa [zero_div] at e
  have rz : Reduces O (τ 12/ρ^2) 0 := by
    rw [a12,div_right_comm]
    have e := zz.div (CubicI.num O 4) (by norm_num)
    rwa [zero_div] at e
  obtain ⟨θ,er⟩ := band_exists st mv g rb nr sr rfl ra rz rc
  refine ⟨st,mv,θ,er,?_⟩
  have link : τ 9*originE h s=(X h)⁻¹ := by
    change τ 9*(S*T*(z2g h s)⁻¹)=(X h)⁻¹
    rw [a9,←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero law.ns law.nt)]
    exact law.az
  have cut := elevate st er (as_member ry) link
  have sub : (fun j => (substJet j).eval τ)=σ := law.ext.read law.ns law.nt
  refine ⟨?_,?_,?_,rb.sh⟩
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4P a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4H a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4G a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
