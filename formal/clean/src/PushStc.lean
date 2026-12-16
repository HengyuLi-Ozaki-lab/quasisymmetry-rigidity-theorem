import HighStc
import MotionStc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong
variable {e : K} {σ : ℕ → K}

theorem constant (s : ℝ) : δ (realInclusion s)=0 :=
  Derivation.map_algebraMap δ (s:ℂ)

noncomputable def correction (a l w t q0 q1 q2 b c d f : K) :=
  (q0+q1*w+q2*w^2)*f + 192*a^2*
    (-2*f*(b+2*c+d)-(l-2*t)*(c*d)+2*(c*f))

theorem dcore (p0 p1 p2 q0 q1 q2 : ℝ) (w t : K) :
    δ (core (realInclusion p0) (realInclusion p1) (realInclusion p2) (realInclusion q0)
      (realInclusion q1) (realInclusion q2) w t) =
    coreW (realInclusion p0) (realInclusion p1) (realInclusion p2) (realInclusion q0)
      (realInclusion q1) (realInclusion q2) w t*δ w+
      (realInclusion q0+realInclusion q1*w+realInclusion q2*w^2)*δ t := by
  simp only [core,coreW,map_add,Derivation.leibniz,smul_eq_mul,dsq,constant]
  ring

theorem push (a l : ℝ) (x t b c d w M N f g i j : K)
    (nx : x≠0) (dx : δ x=x^2+c)
    (db : δ b=x*(2*b+8*c)) (dc : δ c=x*(d-2*c))
    (dd : δ d=x*(i-6*c-d)-x⁻¹*c*d) (dt : δ t=x⁻¹*f)
    (df : δ f=x*(f+g)+x⁻¹*c*f) (dg : δ g=x*j)
    (dM : δ M=N+w*δ t) :
    let G := primitive (realInclusion a) (realInclusion l) t b c d f g M
    x⁻¹*δ (x*G)=x*express (realInclusion a) (realInclusion l) t b d i f g j M+N+
      x⁻¹*(c*G+w*f+192*realInclusion a^2*
        (-2*f*(b+2*c+d)-(realInclusion l-2*t)*(c*d)+2*c*f)) := by
  dsimp only
  simp only [primitive,express,map_add,map_sub,Derivation.leibniz,smul_eq_mul,d₂ 192,d₂ 2,dsq,constant,
    dx,db,dc,dd,df,dg,dM,dt]
  field_simp
  <;> ring

theorem transport (h : Ready u m) (nx : X h≠0) (p0 p1 p2 q0 q1 q2 : ℝ) :
    let p := realInclusion
    let w := W h
    let t := torque h
    let e := (X h)⁻¹
    let b := bend h
    let c := corr h
    let d := dx2 h e
    let f := δ t/e
    let g := δ (δ t)
    let M := core (p p0) (p p1) (p p2) (p q0) (p q1) (p q2) w t
    let N := coreW (p p0) (p p1) (p p2) (p q0) (p q1) (p q2) w t *δ w
    let G := primitive (p m.a) (p m.lam) t b c d f g M
    e*δ (X h*G)=X h*express (p m.a) (p m.lam) t b d (dx3 h e) f g (e*δ g) M+N+
      e*(c*G+correction (p m.a) (p m.lam) w t (p q0) (p q1) (p q2) b c d f) := by
  obtain ⟨db,dc,dd,df⟩ := rawjet h nx
  dsimp only
  have z := push m.a m.lam (X h) (torque h) _ _ _ _ _ _ _ _ _ _ nx
    (show δ (X h)=X h^2+corr h by rw [corr];ring) db dc dd (by field_simp) df
    (show δ (δ (δ (torque h)))=X h*((X h)⁻¹*δ (δ (δ (torque h)))) from
      (mul_inv_cancel_left₀ nx _).symm) (dcore p0 p1 p2 q0 q1 q2 (W h) (torque h))
  unfold correction
  dsimp only at z
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower.Delay
