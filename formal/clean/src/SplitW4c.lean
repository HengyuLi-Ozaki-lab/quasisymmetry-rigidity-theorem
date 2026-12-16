import StairW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

variable {A z : K}

theorem Frame.finish (c : Frame O M r E u) (a : ModeW4b O r 0 A)
    (ma : A ∈ M) (sa : Reduces O A 0)
    (p : Top O M r E u x) (mx : x ∈ M)
    (my : y ∈ M) (oy : y ∈ O) (dy : Reduces O (r*δ y) 0)
    (e : Tiny134 O (E^2/A) (x-E^2/A*y)) : Reduces O y 0 := by
  obtain ⟨k,hk⟩ := p
  let t := E/A*u^k
  have mt : t ∈ M := mul_mem (div_mem c.me ma) (pow_mem c.bu.mem.1 k)
  have nt : ModeW4b O r (1:ℕ) t := by
    have m := (c.modeE.mul a.inv).mul (c.modeU.pow k)
    simpa only [Nat.cast_one,mul_zero,add_zero,neg_zero,mul_one_div] using m
  have e' : Tiny134 O t (x/E*u^k-t*y) := by
    unfold Tiny134 at *
    convert e using 1
    dsimp [t]
    field_simp [c.modeE.2,a.2,c.nu]
    ring
  refine (hk.sweep c.toClock).remove c.toClock (j:=1) (by norm_num) nt mt hk.mem.1 ?_
    my oy dy e'
  intro v w h _ _ _ _ f
  have small : Tiny134 O t v := by
    have tt := sa.mul (Reduces.self
      (⟨_,O.mul_mem _ _ h.2 (O.pow_mem c.iu k)⟩ : O))
    rw [zero_mul] at tt
    unfold Tiny134
    convert tt using 1
    change _ = A*(v/E*(u⁻¹)^k)
    dsimp [t]
    field_simp [c.modeE.2,a.2,c.nu]
    exact mul_comm _ _
  have gone := small.right140 f
  unfold Tiny134 at gone
  rwa [mul_div_cancel_left₀ _ nt.2] at gone

theorem Frame.split (c : Frame O M r E u) (a : ModeW4b O r 0 A)
    (ma : A ∈ M) (sa : Reduces O A 0)
    (p : Strong O M r E u x) (q : Band O M r E z)
    (my : y ∈ M) (oy : y ∈ O) (dy : Reduces O (r*δ y) 0)
    (e : Tiny134 O (E^2) (A*(x+E*z)-E^2*y)) : Reduces O y 0 := by
  have nt : ModeW4b O r (2:ℕ) (E^2/A) := by
    simpa only [mul_one,neg_zero,add_zero,mul_one_div] using (c.modeE.pow 2).mul a.inv
  have b : Top O M r E u (E*z) := by
    unfold Top
    rw [mul_div_cancel_left₀ _ c.modeE.2]
    exact q.bound
  have both := sweep_plus (p.sweep c) (.endpt b) c
  apply both.remove c.toClock (j:=2) (by norm_num) nt (div_mem (pow_mem c.me 2) ma)
     (add_mem p.band.mem.1 (mul_mem c.me q.mem.1)) (fun _ _ => c.finish a ma sa) my oy dy
  unfold Tiny134 at *
  convert e using 1
  field_simp [c.modeE.2,a.2]
  ring

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

