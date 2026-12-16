import IdsBJ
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
variable {h : Ready u m} {O : ValuationSubring K} {η ρ θ T : K} {σ : ℕ → K}

theorem drop {x y : K} (a : Tiny134 O T x) (r : Tiny134 O T (x-y)) : Tiny134 O T y := by
  have e := a.sub r
  rwa [sub_sub_cancel] at e

theorem Arc.rows (v : Arc O σ ρ θ) (c : Stage O (ρ^2) σ)
    (i : Inputs O σ (θ^2*ρ^9)) (l : DeepMotion h O η σ) (tan : Tangent69 h O η) :
    Rows O σ (θ^2*ρ^9) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨⟨p,h,q,b⟩,u,f⟩ := v.defects
  have raw : LowerG O σ (θ^2*ρ^9) := ⟨p,h,q,b⟩
  have cm := pullBJM c i raw
  have cd := pullD l tan cm
  have cq := pullBJQ c i raw cd cm
  have cg := pullBJRow c i raw cd cm cq
  have dg := derivativeBB l tan (by decide +kernel : goodAS ZeroBE.g=true) cg
  rw [identityB] at b
  have q12 := as_member (CubicI.num O 12)
  have q4 := as_member (CubicI.num O 4)
  have a1 := (((dg.mul q12).sub (cm.mul (member131 c.mem dBM))).sub
    (cq.mul (member131 c.mem dBQ))).sub (cg.mul (member131 c.mem dBG))
  have emp : dBB.eval σ=0 := by delta dBB; rw [lit_evalHW1j,Int.cast_zero]
  rw [emp,zero_mul,sub_zero] at b
  have cb := (drop a1 b).cancel (CubicI.num O 12) (by norm_num)
  have db := derivativeBB l tan (by decide +kernel : goodAS ZeroBE.b=true) cb
  rw [identityC] at u
  have a2 := ((((db.mul (as_member (CubicI.num O 108))).sub (cm.mul (member131 c.mem dCM))).sub
    (cq.mul (member131 c.mem dCQ))).sub (cg.mul (member131 c.mem dCG))).sub (cb.mul (member131 c.mem dCB))
  have cc := (drop a2 u).cancel (CubicI.num O 12) (by norm_num)
  have dc := derivativeBB l tan (by decide +kernel : goodAS rowC=true) cc
  rw [identityF] at f
  have a3 := (((((dc.mul q4).sub (cm.mul (member131 c.mem dFM))).sub
    (cq.mul (member131 c.mem dFQ))).sub (cg.mul (member131 c.mem dFG))).sub (cb.mul (member131 c.mem dFB))).sub
      (cc.mul (as_member (CubicI.num O 48)))
  exact ⟨cg,cb,cc,(drop a3 f).cancel (CubicI.num O 4) (by norm_num)⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
