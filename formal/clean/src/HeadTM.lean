import PinTM
import BasicTM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem Site.pin (s : Site h r O χ) (rows : FieldRows h r) :
    valPin (rawU h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
      (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (rawX h 0) (rawX h 1) (rawX h 2)/
        eps h^2∈O := by
  have n := s.clock.ne
  have rem := measuredR s.spot n r rows
  rw [actualPackPin s,actualPin] at rem
  have tails : eqTailPin.read (firstSlots h r χ)∈O :=
    member (slotbound s (as_member s.ru) (fun i => (s.x_mem i).2)) _
  convert O.toSubring.sub_mem (O.toSubring.mul_mem rem (O.pow_mem (as_member s.clock.se) 2))
    tails using 1
  field_simp
  ring

theorem Site.low (s : Site h r O χ) (rows : FieldRows h r) :
    corrX h 0∈O ∧ corrU h χ∈O := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  have n := s.clock.ne
  have mx : rawX h 0∈intrinsic h := (s.x_mem 0).1
  have mu : rawU h∈intrinsic h :=
    mul_mem (pow_mem s.clock.me 2) (pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2)
  have sx : Reduces O (rawX h 0-seed K 0) 0 := by
    have g := s.rx.sub (Reduces.one O).neg
    rw [sub_self] at g
    rw [rawX,pow_one,Function.iterate_zero_apply]
    exact g
  have su : Reduces O (rawU h-turn χ) 0 := by
    have g := s.ru.sub (s.co.specialize χ)
    rw [sub_self] at g
    exact g
  apply twoWay s.clock (sub_mem mx (show seed K 0∈intrinsic h from neg_mem (one_mem _)))
    (sub_mem mu ((intrinsic h).algebraMap_mem _)) sx su s.rem
  intro ρ d p g pd ps A B₀ va vb
  have ju : CommonTL.Jet p (rawU h) (putConstant s.co χ) B₀ := ⟨χ,rfl,vb⟩
  have jx : CommonTL.Jet p (rawX h 0) (-1) A := by
    refine ⟨-1,by rw [map_neg,map_one],?_⟩
    rw [turn,map_neg,map_one]
    exact va
  have jd : CommonTL.Jet p (rawX h 1) 1 ((d-1)*A) := by
    have w := advance 1 jx (frame_x h) g
    rw [Nat.cast_one,neg_mul_neg,one_mul] at w
    exact w
  have je : CommonTL.Jet p (rawX h 2) (-2) ((d-2)*((d-1)*A)) := by
    have w := advance 2 jd (intrinsic_stable h _ (frame_x h)) g
    rw [Nat.cast_ofNat,mul_one] at w
    exact w
  have sub := motion_small g (s.pin rows)
  have h0 := ((((((((((((((((((sqjet ju).mul (p.const (m.a:ℂ))).mul (p.const (m.b:ℂ))).mul (p.const (m.lam:ℂ))).add ((((p.lit 4).mul (sqjet ju)).mul (p.const (m.a:ℂ))).mul jd)).sub ((((p.lit 4).mul (sqjet ju)).mul (p.const (m.a:ℂ))).mul (p.const ((r.p₂ 0):ℂ)))).add ((((p.lit 12).mul (sqjet ju)).mul (p.const (m.a:ℂ))).mul jx)).sub (((p.lit 4).mul (sqjet ju)).mul (p.const (m.a:ℂ)))).add ((((p.lit 2).mul (sqjet ju)).mul (p.const (m.b:ℂ))).mul (p.const ((r.p₂ 2):ℂ)))).add ((((p.lit 16).mul ju).mul (p.const (m.a:ℂ))).mul (sqjet jd))).sub (((((p.lit 32).mul ju).mul (p.const (m.a:ℂ))).mul jd).mul (sqjet jx))).add (((((p.lit 72).mul ju).mul (p.const (m.a:ℂ))).mul jd).mul jx)).sub ((((p.lit 8).mul ju).mul (p.const (m.a:ℂ))).mul jd)).add (((((p.lit 16).mul ju).mul (p.const (m.a:ℂ))).mul je).mul jx)).sub ((((p.lit 16).mul ju).mul (p.const (m.a:ℂ))).mul je)).add ((((p.lit 8).mul ju).mul (p.const (m.a:ℂ))).mul (cubejet jx))).sub ((((p.lit 56).mul ju).mul (p.const (m.a:ℂ))).mul (sqjet jx))).add ((((p.lit 64).mul ju).mul (p.const (m.a:ℂ))).mul jx))
  have res := h0.zero_rate (by
    unfold valPin at sub
    simpa only [Nat.cast_ofNat] using sub)
  apply bottom_x s pd (small_shift pd ps).1 (raw_transport s g jx ju)
  unfold stepR
  simp only [Nat.cast_ofNat,zero_mul,mul_zero,add_zero,zero_add,zero_sub,sub_zero] at res
  linear_combination res

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
