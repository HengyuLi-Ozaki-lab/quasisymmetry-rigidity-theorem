import MixW0j
import MemPW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 340000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
variable {x y b R : ResidueField O}

theorem readPW0j (r : Remaining) (rows : FieldRows h r) (g : InputsW0j h O e R x y b) :
    let z := b+y
    let a := R+y+2*x
    z^2*(3*b*z-2*b^2+10*b*a+2*b*x+4*(a+R)*a+4*a^2-8*a*x)=0 := by
  intro z a
  letI : CharZero (ResidueField O) := g.co.characteristic
  let t := (k h)⁻¹
  let s := (W h)⁻¹
  have co := g.co
  obtain ⟨tk,hs,md,mf,_,vz,vp,vq,_,va⟩ := dataW0j g
  have cq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have m₁ := smulW1f g.te (memmixP1W0j (re m.a) cq (re m.lam) (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (as_member g.st) (as_member g.te)
    (as_member hs) tk (as_member g.hw) (as_member g.hx) md (as_member vz) (as_member vp) (as_member vq))
  have m₂ := smulW1f hs (memmixP2W0j (re m.a) (as_member g.st) (as_member hs)
    (as_member g.hw) (as_member g.hx) md mf)
  have van := mixNormPW0j (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (k h) t (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) e s
  dsimp only [t,s] at van
  rw [exactW1i h r rows,mul_zero] at van
  have c2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have c3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have c4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have c8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have c10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have q1 := ((c3.mul va).mul (vz.pow 2)).sub ((c2.mul (g.hw.pow 2)).mul (vz.pow 2))
  have q2 := (q1.add (((c10.mul g.hw).mul vp).mul vz)).add (((c2.mul g.hw).mul g.hx).mul (vz.pow 2))
  have q3 := (q2.add ((c4.mul vq).mul vz)).add (c4.mul (vp.pow 2))
  have q4 := ((q3.sub (((c8.mul vp).mul g.hx).mul vz)).add m₁).add m₂
  rw [←van] at q4
  dsimp only [z,a]
  linear_combination q4.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
