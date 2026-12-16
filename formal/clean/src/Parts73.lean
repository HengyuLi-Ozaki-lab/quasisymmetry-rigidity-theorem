import Jets73
import Data73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

include co st g hw hu hx hy hd he in
theorem parts73 :
    let s := -2*v
    let a := putConstant co (m.a:ℂ)
    Reduces O (η * read55 h r partA73) (13*s^3*w*y) ∧
    Reduces O (η^4 * read55 h r partB73) (8*a^2*s*F73 x y) := by
  intro s a
  obtain ⟨rx,ri,rj,rl,rs,rp,rq,rr⟩ := jets73 h co st g hw hu hx hy hd he
  let p := δ (δ (W h))
  let q := δ p
  let z := δ q
  let x1 := (k h)⁻¹ * δ^[1] (k h)
  let x2 := (k h)⁻¹ * δ^[2] (k h)
  let x3 := (k h)⁻¹ * δ^[3] (k h)
  let x4 := (k h)⁻¹ * δ^[4] (k h)
  let s₀ := q68 h + W h^2 + δ (W h)
  let a₀ := realInclusion m.a
  have one : δ (W h) = a₀*δ^[1] (j h) := (scaled_rates68 h 1).symm
  have two : p = a₀*δ^[2] (j h) := (scaled_rates68 h 2).symm
  have three : q = a₀*δ^[3] (j h) := (scaled_rates68 h 3).symm
  have four : z = a₀*δ^[4] (j h) := (scaled_rates68 h 4).symm
  have ta : read55 h r partA73 = 13*s₀^2*W h*(2*x1*s₀+p) := by
    unfold s₀
    rw [two,one,shear h]
    rfl
  have tb : read55 h r partB73 =
      8*a₀^2 * ((((6*x1^4*s₀ - 6*x1^3*p) - (18*x1^2*x2*s₀ + 7*x1^2*q)) -
        (15*x1*x2*p + 2*x1*x3*s₀)) - (x1*z+3*x2^2*s₀) + ((x3*p+x4*s₀)-x2*q)) := by
    unfold s₀
    rw [four,three,two,one,shear h]
    rfl
  have ra : Reduces O a₀ a := co.specialize (m.a:ℂ)
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have r7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have r8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have r13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have r15 : Reduces O 15 15 := by simpa only [map_ofNat] using co.specialize (15:ℂ)
  have r18 : Reduces O 18 18 := by simpa only [map_ofNat] using co.specialize (18:ℂ)
  rw [ta,tb]
  constructor
  · dsimp only [s,s₀,x1,p]
    convert (((r13.mul (rs.pow 2)).mul hw).mul (((r2.mul rx).mul rs).add rp)) using 1 <;> ring
  · have t1 := ((r6.mul (rx.pow 4)).mul rs).sub ((r6.mul (rx.pow 3)).mul rp)
    have t2 := (((r18.mul (rx.pow 2)).mul ri).mul rs).add ((r7.mul (rx.pow 2)).mul rq)
    have t3 := (((r15.mul rx).mul ri).mul rp).add (((r2.mul rx).mul rj).mul rs)
    have t4 := (rx.mul rr).add ((r3.mul (ri.pow 2)).mul rs)
    have t5 := ((rj.mul rp).add (rl.mul rs)).sub (ri.mul rq)
    have out := (r8.mul (ra.pow 2)).mul ((((t1.sub t2).sub t3).sub t4).add t5)
    dsimp only [s,s₀,x1,x2,x3,x4,z,q,p,F73]
    dsimp only [K2_73,K3_73,K4_73,W3_73,W4_73] at out
    convert out using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
