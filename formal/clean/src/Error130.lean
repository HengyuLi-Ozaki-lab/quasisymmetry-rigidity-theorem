import Assembly129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

variable {η ρ g s r H q e : K} {d t : ResidueField O}

/-- At order four the negligible terms include g^4 times any infinitesimal.
No principal uniformizer or estimate on A/g is needed. -/
def Error130 (O : ValuationSubring K) (g s : K) : Prop := Reduces O (s/g^4) 0

theorem Error130.add (hs : Error130 O g s) (hr : Error130 O g r) :
    Error130 O g (s+r) := by
  unfold Error130 at *
  rw [add_div]
  simpa only [zero_add] using hs.add hr

theorem Error130.sub (hs : Error130 O g s) (hr : Error130 O g r) :
    Error130 O g (s-r) := by
  unfold Error130 at *
  rw [sub_div]
  simpa only [sub_self] using hs.sub hr

theorem Error130.mul (hs : Error130 O g s) (hr : r ∈ O) : Error130 O g (r*s) := by
  unfold Error130 at *
  rw [mul_div_assoc]
  simpa only [mul_zero] using (Reduces.self (⟨_,hr⟩ : O)).mul hs

theorem Error130.tail (ng : g ≠ 0) (sm : Reduces O s 0) (hr : r ∈ O) :
    Error130 O g (g^4*s*r) := by
  unfold Error130
  rw [mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 4 ng)]
  simpa only [zero_mul] using sm.mul (Reduces.self (⟨_,hr⟩ : O))

theorem Error130.cancel (hs : Error130 O g (r*s)) (hr : Reduces O r t) (nt : t ≠ 0) :
    Error130 O g s := by
  unfold Error130 at *
  rw [mul_div_assoc] at hs
  have aux := hs.div hr nt
  rwa [mul_div_cancel_left₀ _ (hr.nonzero nt),zero_div] at aux

theorem Error130.pivot (co : ConstantsIn O) (hs : Error130 O g ((2+g*r)*s))
    (sg : Reduces O g 0) (ir : r ∈ O) : Error130 O g s := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have unit := two.add (sg.mul (Reduces.self (⟨_,ir⟩ : O)))
  rw [zero_mul,add_zero] at unit
  exact hs.cancel unit two_ne_zero

/-- A first-order differential certificate. The residue multiplying H may
be any unit, allowing elimination without computing a graph parametrization. -/
theorem balance130 (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (ng : g ≠ 0)
    (ms : s ∈ intrinsic h) (hs : Error130 O g s) (ie : e ∈ O)
    (uq : Reduces O q t) (nt : t ≠ 0)
    (row : Error130 O g (e*(ρ*δ s)-q*(g^2*H))) :
    Reduces O (H/g^2) 0 := by
  have dr : Error130 O g (ρ*δ s) := rate105 h tan nd scale ms hs
  have tmp := (dr.mul ie).sub row
  rw [sub_sub_cancel] at tmp
  have out := tmp.cancel uq nt
  unfold Error130 at out
  rwa [show (4:ℕ) = 2+2 by decide,pow_add,mul_div_mul_left _ _ (pow_ne_zero 2 ng)] at out

end QSR.Integration.Ord.AxisField.Lower

