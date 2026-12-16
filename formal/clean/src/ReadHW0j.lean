import MixW0j
import MemHW0j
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

theorem readHW0j (r : Remaining) (rows : FieldRows h r) (g : InputsW0j h O e R x y b) :
    6*b*(b+y)^3*(13*R+18*y+26*x)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let t := (k h)⁻¹
  let s := (W h)⁻¹
  have co := g.co
  obtain ⟨tk,hs,md,mf,mg,vz,vp,vq,mr,va⟩ := dataW0j g
  have cq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have m₁ := smulW1f g.te (memmixH1W0j (re m.a) cq (re m.lam) (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1)) (re (r.m₂ 2))
    (re (r.f₃ 0)) (re (r.f₃ 1)) (re (r.f₃ 2)) (re (r.f₃ 3)) (re r.n₂)
    (as_member g.st) (as_member g.te) (as_member hs) tk (as_member g.hw) (as_member g.hx)
    md mf mg (as_member vz) (as_member vp) (as_member vq))
  have m₂ := smulW1f hs (memmixH2W0j (re m.a) (as_member g.st) (as_member hs)
    (as_member g.hw) (as_member g.hx) md mf mg (as_member vz) (as_member vp) (as_member vq) mr)
  have van := mixNormHW0j (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
    (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
    (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
    (k h) t (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
    (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) e s
  dsimp only [t,s] at van
  rw [exactHW1j_zero h r rows,mul_zero] at van
  have c30 : Reduces O 30 30 := by simpa only [map_ofNat] using co.specialize (30:ℂ)
  have c78 : Reduces O 78 78 := by simpa only [map_ofNat] using co.specialize (78:ℂ)
  have q1 := ((c30.mul va).mul (vz.pow 3)).sub ((c30.mul (g.hw.pow 2)).mul (vz.pow 3))
  have q2 := ((q1.add (((c78.mul g.hw).mul vp).mul (vz.pow 2))).add m₁).add m₂
  rw [←van] at q2
  linear_combination q2.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
