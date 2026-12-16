import ApplyBG
import Jet11BG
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
variable {h : Ready u m} {O : ValuationSubring K} {s : ℂ} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}


theorem interiorBG (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) (nw : w≠0) (inside : InteriorBB h O s) :
    RefinedBG h O s ∧ Jet11BG h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  have org := OriginAG.localConstraints r rows st g hw hu face dq data pole hp hq hn
  have a := org.chart
  obtain ⟨σ,d⟩ := dataOf r rows st g hw hu face dq data a
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hs : putConstant co s≠0 := by
    rw [data.sign];exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)

  let ρ := originX h
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  let τ := liftJet h s (FourthAT.scatter h r σ)
  have c₀ := d.scatter co
  have bound := (localBounds r rows st g hw hu face dq data pole hp hq hn).bound
  obtain ⟨nr,t₀,nt₀,rt,rz,ry⟩ := inside
  have src : SourceBG h O (X h)⁻¹ ρ τ := physicalBG d rows st g a hw hu face mz data.nonzero hs
    bound nr a.redX (selfMemBG O nr) (as_member ry)
  have sg : 2*τ 2*τ 0=S := c₀.law.ext.sign
  have r9 : τ 9=originA h s/(S*T) := rfl
  have r12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have r14 : τ 14=T := c₀.law.ext.temp
  have r1 : τ 1=W h := c₀.old.w
  have ax : postBG τ ρ=(originA h s/S)/ρ^2 := by
    rw [postBG,r9,r14,←div_div,div_mul_cancel₀ _ c₀.law.nt]
  have ay : midBG τ ρ=originE h s/ρ := by
    change 8*τ 2*τ 0*τ 14*((z2g h s)⁻¹/4)/ρ=S*T*(z2g h s)⁻¹/ρ
    rw [r14,←sg];ring
  have az : endBG τ ρ=shift h s/ρ^2 := by
    rw [endBG,r12];ring
  have rT : Reduces O (postBG τ ρ) t₀ := by rw [ax,div_div];exact rt
  have rY : Reduces O (midBG τ ρ) (4-16*t₀) := by rw [ay];exact ry
  have rZ : Reduces O (endBG τ ρ) (8*t₀) := by rw [az];exact rz
  have rW : Reduces O (τ 1) w := by rw [r1];exact hw
  obtain ⟨quarter,ε,ζ,vel⟩ := src.conclude rfl rW nw nt₀ rT rY rZ
  rw [ax] at quarter vel
  rw [epsBG,ay,ax] at ε
  simp only [etaBG,az,ax,r1,r14,←mul_div_assoc _ (W h) T] at ζ
  exact ⟨⟨quarter,ε,ζ⟩,vel⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
