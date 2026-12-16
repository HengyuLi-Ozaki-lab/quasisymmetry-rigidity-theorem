import ShapeBG
import DominanceBG
import InspectBG
import ProjectBG
import JetBBG
import JetCBG
import JetFBG
import JetEBG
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
variable {h : Ready u m} {O : ValuationSubring K} {η ρ ω : K}
variable {σ : ℕ → K} {s : ℂ}
variable {t w : ResidueField O}

theorem setupBGLines (a : SourceBG h O η ρ σ) (e : σ 10=ρ)
    (wt : Reduces O (σ 1) w) (nw : w≠0) (nt : t≠0)
    (ra : Reduces O (postBG σ ρ) t)
    (ry : Reduces O (midBG σ ρ) (4-16*t))
    (rz : Reduces O (endBG σ ρ) (8*t)) :
    DataLineBG O (localBG σ ρ) := by
  letI : CharZero (ResidueField O) := a.stage.co.characteristic
  obtain ⟨T,rt,nT⟩ := a.stage.t
  have rwt := wt.div rt nT
  have eps : Reduces O (epsBG σ ρ) 0 := by
    have q := (((ry.sub (CubicI.num O 4)).add ((CubicI.num O 16).mul ra)).sub
      (((CubicI.num O 32).mul a.sr).mul ra))
    simp only [Nat.cast_ofNat,mul_zero,zero_mul,sub_zero] at q
    rw [show (4:ResidueField O)-16*t-4+16*t=0 by ring] at q
    exact q
  have eta : Reduces O (etaBG σ ρ) 0 := by
    have q := (rz.sub ((CubicI.num O 8).mul ra)).add (a.sr.mul
      (((CubicI.num O 16).mul (ra.pow 2)).add
        ((((CubicI.num O 40).mul ra).mul ((Reduces.one O).sub ((CubicI.num O 4).mul ra))).mul rwt)))
    simp only [zero_mul,add_zero,Nat.cast_ofNat,sub_self] at q
    exact q
  refine ⟨a.stage.co,?_,a.nr,a.sr,eps,eta,a.stage.a,a.stage.t,⟨_,rwt,div_ne_zero nw nT⟩,⟨_,ra,nt⟩⟩
  intro j
  unfold localBG
  split_ifs
  · exact as_member ra
  · exact as_member a.sr
  · exact as_member eps
  · exact as_member eta
  · exact as_member rwt
  · exact a.stage.mem j

theorem SourceBG.lines (a : SourceBG h O η ρ σ) (e : σ 10=ρ)
    (g : QuadBG.Setup O (localBG σ ρ) ω) :
    LinesBG O (localBG σ ρ) ω := by
  have q := a.project
  exact ⟨projectLinearBG a e g q.b (by decide) checkGridB testJetB,
    projectLinearBG a e g q.c (by decide) checkGridC testJetC,
    projectLinearBG a e g q.f (by decide) checkGridF testJetF,
    projectLinearBG a e g q.e (by decide) checkGridE testJetE⟩

theorem SourceBG.conclude (a : SourceBG h O η ρ σ) (e : σ 10=ρ)
    (wt : Reduces O (σ 1) w) (nw : w≠0) (nt : t≠0)
    (ra : Reduces O (postBG σ ρ) t)
    (ry : Reduces O (midBG σ ρ) (4-16*t))
    (rz : Reduces O (endBG σ ρ) (8*t)) :
    Reduces O (postBG σ ρ) (1/4) ∧ epsBG σ ρ/ρ^2∈O ∧ etaBG σ ρ/ρ^2∈O ∧
      (σ 11/ρ^2+1+8*postBG σ ρ-32*ρ*(postBG σ ρ)^2)/ρ^2∈O := by
  have hd := setupBGLines a e wt nw nt ra ry rz
  obtain ⟨d,q⟩ := hd.fix (fun g => a.lines e g)
  exact ⟨q,d.ux,d.uz,velocityBG a e d⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
