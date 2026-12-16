import WideBG
import AttachBB
import OrderPBG
import OrderHBG
import OrderGBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

structure SourceBG (h : Ready u m) (O : ValuationSubring K) (η ρ : K) (σ : ℕ → K) : Prop where
  nr : ρ≠0
  sr : Reduces O ρ 0
  stage : Stage O (ρ^2) σ
  motion : MotionBG h O η σ
  tangent : Tangent69 h O η
  sh : Shear8 σ
  p : Tiny134 O (σ 9*(ρ^2)^5) (rawPBG.eval σ)
  g : Tiny134 O (σ 9*(ρ^2)^5) (rawGBG.eval σ)
  hrow : Tiny134 O (σ 9*(ρ^2)^5) (rawHBG.eval σ)

theorem cutBG {ν E : K} (iv : ν/ρ^2∈O) (nv : ν≠0)
    (we : E/ρ∈O) (link : ν*E=η) :
    η^4/(ν*(ρ^2)^5)∈O := by
  have v := O.toSubring.mul_mem (O.pow_mem iv 3) (O.pow_mem we 4)
  rw [div_pow,div_pow,div_mul_div_comm,←pow_mul,←pow_add] at v
  rw [←link,mul_pow,pow_succ' ν,mul_assoc,mul_div_mul_left _ _ nv,←pow_mul]
  exact v

theorem physicalBG (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    {co : ConstantsIn O} {w v t p c q e : ResidueField O}
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (bounds : Bounded h O s) (nr : ρ≠0) (sr : Reduces O ρ 0)
    (wx : originX h/ρ∈O) (we : originE h s/ρ∈O) :
    SourceBG h O (X h)⁻¹ ρ (liftJet h s (FourthAT.scatter h r σ)) := by
  let τ := liftJet h s (FourthAT.scatter h r σ)
  have c := a.scatter co
  have ip := O.pow_mem wx 2
  have iq := O.toSubring.mul_mem wx we
  have ir := O.pow_mem we 2
  rw [div_pow] at ip ir
  rw [div_mul_div_comm,←pow_two] at iq
  have ss := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at ss
  obtain ⟨wh,wa⟩ := bounds ρ nr wx we
  obtain ⟨st,mv,rb⟩ := c.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,nr,sr⟩ (pow_ne_zero _ nr) ss ip iq ir wh wa
  have link : τ 9*originE h s=(X h)⁻¹ := by
    let S := algebraMap ℂ K s
    let T := (X h)⁻¹*k h^2
    have w : τ 9=originA h s/(S*T) := rfl
    change τ 9*(S*T*(z2g h s)⁻¹)=(X h)⁻¹
    rw [w,←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero c.law.ns c.law.nt)]
    exact c.law.az
  have cut := cutBG st.frame.ic st.nz we link
  refine ⟨nr,sr,st,scatterMotionBG mv,g,rb.sh,?_,?_,?_⟩
  · exact rescale (pow_ne_zero 4 g.ne) cut (orderPBG a rows co st0 g
      (as_member hw) (as_member hu) (as_member face.speed))
  · exact rescale (pow_ne_zero 4 g.ne) cut (orderGBG a rows co st0 g
      (as_member hw) (as_member hu) (as_member face.speed))
  · exact rescale (pow_ne_zero 4 g.ne) cut (orderHBG a rows co st0 g
      (as_member hw) (as_member hu) (as_member face.speed))

theorem SourceBG.atScale (a : SourceBG h O η ρ σ) : CutBB.At O σ ρ :=
  CutBB.frame_at (squareFrame a.stage a.nr a.sr)

theorem SourceBG.pull (a : SourceBG h O η ρ σ) {r f : Form65} {t : CutBB.Tape} {z : K}
    {v : ResidueField O} (j : ℤ)
    (small : Tiny134 O (σ 9*(ρ^2)^5) (r.eval σ))
    (test : CutBB.verify 10 6 1 (.mul (.lit j) r)
      (.mul (.lit 2) (.mul (.atom 14) f)) t=true)
    (eq : σ 14*f.eval σ=σ 9*z) (rz : Reduces O z v) (nz : v≠0) :
    Tiny134 O ((ρ^2)^5) (t.exact.eval σ) := by
  obtain ⟨p,q⟩ := a.atScale.pull a.stage test
  rw [pow_one,pow_succ (ρ^2) 5,mul_comm ((ρ^2)^5),←mul_assoc,div_mul_cancel₀ _ a.stage.frame.nr] at p
  rw [mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,eq,mul_assoc ((2:ℤ):K),mul_assoc (σ 9)] at p
  have val := (small.num j).right140 p
  have z0 := val.unit138 a.stage.co 2 (by decide)
  unfold Tiny134 at z0
  rw [mul_div_mul_left _ _ a.stage.nz] at z0
  have z1 := Tiny134.cancel z0 rz nz
  rw [←pow_mul] at z1 ⊢
  have result := q.add z1
  rwa [sub_add_cancel] at result

end QSR.Integration.Ord.AxisField.Lower.OriginAS
