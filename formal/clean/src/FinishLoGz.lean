import LabelsGz
import RulesGz
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionGz
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe FastGf PackT
open ReadingTi ReadingTi.Reader
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 980000000
set_option maxRecDepth 380000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}

theorem rejectLo {w t A : ℂ} (rows : FieldRows h r) (o : OneTc m r) (hq : r.p₂ 1=0)
    (nw : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (te : t^2=((tcE m r):ℂ)) (ts : t^2=-1)
    (na : A≠0) (hd : ∀ z∈intrinsic h, δ z= -(X h)*((k h)⁻¹*D z))
    (p : Reader h O (k h)⁻¹ α D (3/5) (6/5) 0 1)
    (pw : p.approx (W h) w (0) 0)
    (px : p.approx (X h) w (0) (w*A))
    (pt : p.approx (torque h/k h) t (0) (-5*t*A/6)) : False := by
  have e : tcE m r=-1 := by apply Complex.ofReal_injective;rw [←te,ts];norm_num
  have nk := Complex.ofReal_ne_zero.mpr m.a_ne
  have nt : t≠0 := by intro t0;rw [t0] at ts;norm_num at ts
  let M := p.read (X h)/w
  let N := p.read (torque h/k h)/t
  let σ := env m r w t M N A
  have ph : p.Physical := ⟨rfl,hd,pw.flat,px.flat,pt.flat⟩
  have mo : p.Mode σ lawLo.flag lawLo.lo lawLo.hi := by
    refine ⟨nz _ _ _ _ _ _ _ nw,?_,?_,rfl,rfl⟩
    · change (((3:ℕ):ℂ) / ((5:ℕ):ℂ))=3/5
      norm_num
    · change (((6:ℕ):ℂ) / ((5:ℕ):ℂ))=6/5
      norm_num
  have ric := p.riccati rfl hd pw px pt
  have fw : p.Valid σ (W h) lawLo.shear := by
    change p.Valid σ (W h) (Cell.terms (.atom 2) (.lit 0) (.lit 0) (.lit 0))
    apply mo.terms
    change p.Jet (W h) (w) (((0:ℕ):ℂ)) (((0:ℕ):ℂ)) (((0:ℕ):ℂ))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨wm h,?_,?_⟩
    · convert pw using 1 <;> ring
    · apply mul_left_cancel₀ (mul_ne_zero (show (2-(6/5):ℂ)≠0 by norm_num) nw)
      rw [ric]
      field_simp [nw]
      <;> ring
  have fx : p.Valid σ (X h) lawLo.speed := by
    change p.Valid σ (X h) (Cell.terms (.atom 2) (.lit 0) (.mul (.atom 7) (.atom 2)) (.mul (.atom 5) (.atom 2)))
    apply mo.terms
    change p.Jet (X h) (w) (((0:ℕ):ℂ)) ((A * w)) ((M * w))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨xm h,?_,?_⟩
    · convert px using 1 <;> ring
    · unfold M
      field_simp [nw,nk,nt]
      <;> ring
  have ft : p.Valid σ (torque h/k h) lawLo.twist := by
    change p.Valid σ (torque h/k h) (Cell.terms (.atom 1) (.lit 0) (.div (.mul (.mul (.neg (.lit 5)) (.atom 7)) (.atom 1)) (.lit 6)) (.mul (.atom 6) (.atom 1)))
    apply mo.terms
    change p.Jet (torque h/k h) (t) (((0:ℕ):ℂ)) (((((-((5:ℕ):ℂ)) * A) * t) / ((6:ℕ):ℂ))) ((N * t))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨tm h,?_,?_⟩
    · convert pt using 1 <;> ring
    · unfold N
      field_simp [nw,nk,nt]
      <;> ring
  have ch : p.Chart r σ lawLo :=
    ⟨ph,mo,labelsLo h r w t M N A o hq sq e,fw,fx,ft⟩
  unfold σ env at ch
  exact ruleLo rows ch ts na

end QSR.Integration.Ord.AxisField.Lower.FractionGz
