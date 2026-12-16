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

theorem rejectHi {w t A : ℂ} (rows : FieldRows h r) (o : OneTc m r) (hq : r.p₂ 1=0)
    (nw : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (te : t^2=((tcE m r):ℂ)) (ts : t^2=-1/4)
    (na : A≠0) (hd : ∀ z∈intrinsic h, δ z= -(X h)*((k h)⁻¹*D z))
    (p : Reader h O (k h)⁻¹ α D (3/2) (5/2) 1 0)
    (pw : p.approx (W h) w (-2*(m.a:ℂ)*t/w) 0)
    (px : p.approx (X h) w (-7*(m.a:ℂ)*t/(6*w)) (w*A))
    (pt : p.approx (torque h/k h) t ((m.lam:ℂ)/2+5*(m.a:ℂ)/(24*w^2)) (-2*t*A)) : False := by
  have e : tcE m r=-1/4 := by apply Complex.ofReal_injective;rw [←te,ts];norm_num
  have nk := Complex.ofReal_ne_zero.mpr m.a_ne
  have nt : t≠0 := by intro t0;rw [t0] at ts;norm_num at ts
  let M := w*p.read (X h)/((m.a:ℂ)*t)
  let N := w^2*p.read (torque h/k h)/(m.a:ℂ)
  let σ := env m r w t M N A
  have ph : p.Physical := ⟨rfl,hd,pw.flat,px.flat,pt.flat⟩
  have mo : p.Mode σ lawHi.flag lawHi.lo lawHi.hi := by
    refine ⟨nz _ _ _ _ _ _ _ nw,?_,?_,rfl,rfl⟩
    · change (((3:ℕ):ℂ) / ((2:ℕ):ℂ))=3/2
      norm_num
    · change (((5:ℕ):ℂ) / ((2:ℕ):ℂ))=5/2
      norm_num
  have ric := p.riccati rfl hd pw px pt
  have fw : p.Valid σ (W h) lawHi.shear := by
    change p.Valid σ (W h) (Cell.terms (.atom 2) (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.atom 2)) (.lit 0) (.div (.mul (.mul (.mul (.neg (.lit 4)) (.atom 7)) (.atom 0)) (.atom 1)) (.atom 2)))
    apply mo.terms
    change p.Jet (W h) (w) (((((-((2:ℕ):ℂ)) * (m.a:ℂ)) * t) / w)) (((0:ℕ):ℂ)) ((((((-((4:ℕ):ℂ)) * A) * (m.a:ℂ)) * t) / w))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨wm h,?_,?_⟩
    · convert pw using 1 <;> ring
    · apply mul_left_cancel₀ (mul_ne_zero (show (2-(5/2):ℂ)≠0 by norm_num) nw)
      rw [ric]
      field_simp [nw]
      <;> ring
  have fx : p.Valid σ (X h) lawHi.speed := by
    change p.Valid σ (X h) (Cell.terms (.atom 2) (.div (.mul (.mul (.neg (.lit 7)) (.atom 0)) (.atom 1)) (.mul (.lit 6) (.atom 2))) (.mul (.atom 7) (.atom 2)) (.div (.mul (.mul (.atom 5) (.atom 0)) (.atom 1)) (.atom 2)))
    apply mo.terms
    change p.Jet (X h) (w) (((((-((7:ℕ):ℂ)) * (m.a:ℂ)) * t) / (((6:ℕ):ℂ) * w))) ((A * w)) ((((M * (m.a:ℂ)) * t) / w))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨xm h,?_,?_⟩
    · convert px using 1 <;> ring
    · unfold M
      field_simp [nw,nk,nt]
      <;> ring
  have ft : p.Valid σ (torque h/k h) lawHi.twist := by
    change p.Valid σ (torque h/k h) (Cell.terms (.atom 1) (.add (.div (.mul (.lit 5) (.atom 0)) (.mul (.lit 24) (.pow (.atom 2) 2))) (.div (.atom 3) (.lit 2))) (.mul (.mul (.neg (.lit 2)) (.atom 7)) (.atom 1)) (.div (.mul (.atom 6) (.atom 0)) (.pow (.atom 2) 2)))
    apply mo.terms
    change p.Jet (torque h/k h) (t) ((((((5:ℕ):ℂ) * (m.a:ℂ)) / (((24:ℕ):ℂ) * (w^2))) + ((m.lam:ℂ) / ((2:ℕ):ℂ)))) ((((-((2:ℕ):ℂ)) * A) * t)) (((N * (m.a:ℂ)) / (w^2)))
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    refine ⟨tm h,?_,?_⟩
    · convert pt using 1 <;> ring
    · unfold N
      field_simp [nw,nk,nt]
      <;> ring
  have ch : p.Chart r σ lawHi :=
    ⟨ph,mo,labelsHi h r w t M N A o hq sq e,fw,fx,ft⟩
  unfold σ env at ch
  exact ruleHi rows ch ts na

end QSR.Integration.Ord.AxisField.Lower.FractionGz
