import FastW0k
import MemHW0k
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

theorem stopFastW0k (r : Remaining) (rows : FieldRows h r) {s : K} {Y : ResidueField O}
    (fast : FastW0k h O e s R Y) : False := by
  have g := fast.inputs
  letI : CharZero (ResidueField O) := g.co.characteristic
  let t := (k h)⁻¹
  have co := g.co
  obtain ⟨_,_,md,mf,mg,_,_,_,_,va⟩ := dataW0j g
  rw [neg_add_cancel,mul_zero] at va
  obtain ⟨vp,vq,mr⟩ := thirdMemW0j g fast.ms fast.ns vmemW1i fast.der fast.unit
  rw [mul_one] at vp
  have cq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have vz := fast.unit
  have m₁ := smulW1f g.te (memtailH1W0k (re m.a) cq (re m.lam) (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1)) (re (r.m₂ 2))
    (re (r.f₃ 0)) (re (r.f₃ 1)) (re (r.f₃ 2)) (re (r.f₃ 3)) (re r.n₂)
    (as_member g.st) (as_member g.te) (as_member fast.smallX) (as_member fast.smallK)
    (as_member g.hw) (as_member g.hx) md mf mg (as_member vz) (as_member vp) (as_member vq))
  have m₂ := smulW1f fast.smallX (memtailH2W0k (re m.a) (as_member fast.smallX)
    (as_member g.hw) (as_member g.hx) md mf mg (as_member vz) (as_member vp) (as_member vq) mr)
  have m₃ := smulW1f fast.smallK (memtailH3W0k (re m.a) cq (re m.lam)
    (re (r.p₂ 0)) (re (r.p₂ 2)) (as_member fast.smallK)
    (as_member g.hw) (as_member g.hx) md (as_member vz) (as_member vp) (as_member vq))
  have m₄ := smulW1f va (memtailH4W0k (as_member vz))
  have van := normHW0k (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
    (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
    (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
    (k h) t (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
    (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) e s (s*X h) fast.rep
  dsimp only [t] at van
  rw [exactHW1j_zero h r rows,mul_zero] at van
  have c30 : Reduces O 30 30 := by simpa only [map_ofNat] using co.specialize (30:ℂ)
  have c78 : Reduces O 78 78 := by simpa only [map_ofNat] using co.specialize (78:ℂ)
  have q1 := (c30.neg.mul (g.hw.pow 2)).mul (vz.pow 3)
  have q2 := ((((q1.add (((c78.mul g.hw).mul vp).mul (vz.pow 2))).add m₁).add m₂).add m₃).add m₄
  rw [←van] at q2
  apply stopHW0k fast.pos fast.rising
  linear_combination q2.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
