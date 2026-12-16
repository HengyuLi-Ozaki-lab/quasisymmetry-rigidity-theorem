import HeadN1s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

noncomputable def measuredN1s (h : Ready u m) (r : Remaining) (e : K) :=
  headN1s e (e^2*k h^2) (e^2*δ (X h)) (W h)
    (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0))
    (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)/realInclusion m.a)

theorem readN1s (r : Remaining) (g : MovingW0j h O e 1)
    {i j : ResidueField O} (rb : Reduces O (bendN1q h e/e) i)
    (rx : Reduces O (corrN1q h e/e) j) (rel : i= -8*j) :
    Reduces O (measuredN1s h r e/e) (-240*i) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have re (z : ℝ) : realInclusion z∈O := g.co (z:ℂ)
  have nu := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have t := (g.co.specialize (r.p₂ 2:ℂ)).div (g.co.specialize (m.a:ℂ)) nu
  have err := memN1s (as_member g.te) (as_member rb) (as_member rx)
    g.iw (re m.b) (re m.lam) (re (r.p₂ 0)) (re (r.p₂ 1)) (as_member t)
  have p : Reduces O 480 480 := by simpa only [map_ofNat] using g.co.specialize (480:ℂ)
  have q : Reduces O 1920 1920 := by simpa only [map_ofNat] using g.co.specialize (1920:ℂ)
  have u := ((p.neg.mul rb).sub (q.mul rx)).add (smulW1f g.te err)
  have eq := splitN1s e (bendN1q h e/e) (corrN1q h e/e) (W h) (realInclusion m.b)
    (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
    (realInclusion (r.p₂ 2)/realInclusion m.a)
  rw [mul_div_cancel₀ _ g.ne,mul_div_cancel₀ _ g.ne,bendN1q,add_sub_cancel_right,
    corrN1q,add_comm 1,sub_add_cancel] at eq
  unfold measuredN1s
  rw [eq,mul_div_cancel_left₀ _ g.ne]
  convert u using 1
  rw [rel]
  ring

end QSR.Integration.Ord.AxisField.Lower
