import FourRows

/-! Separate every Laurent coefficient on the same normalized conic.
Only the seven used by the degree-four certificate are then translated
to the integer-coefficient expressions in PinFastTerms. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Target QSR.LocalJet QSR.PinCert

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

variable (c M t : ℝ) (z : High) (q : Free)

theorem row_num0 :
    xM2 c M t z = num0 c M t (z.free q) / (3*M*c^3) := by
  unfold xM2
  congr 1
  norm_num [num0,High.free,rc,rm,rs,rp]
  ring

theorem row_num1 :
    xM1 c M t z = num1 c M t (z.free q) / (6*M*c^5) := by
  unfold xM1
  congr 1
  norm_num [num1,High.free,rc,rm,rs,rp]
  ring

theorem row_num2 :
    z00 c M t z = num2 c M t (z.free q) / (16*M*c^7) := by
  unfold z00
  congr 1
  norm_num [num2,High.free,rc,rm,rs,rp]
  ring

theorem row_num3 :
    x00 c M t z = num3 c M t (z.free q) / (96*M*c^9) := by
  unfold x00
  congr 1
  norm_num [num3,High.free,rc,rm,rs,rp]
  ring

theorem row_num4 :
    y01 c M t z = num4 c M t (z.free q) / (24*M*c^6) := by
  unfold y01
  congr 1
  norm_num [num4,High.free,rc,rm,rs,rp]
  ring

theorem row_num5 :
    z10 c M t z = num5 c M t (z.free q) / (32*M*c^7) := by
  unfold z10
  congr 1
  norm_num [num5,High.free,rc,rm,rs,rp]
  ring

theorem row_num6 :
    x10 c M t z = num6 c M t (z.free q) / (96*M*c^9) := by
  unfold x10
  congr 1
  norm_num [num6,High.free,rc,rm,rs,rp]
  ring

/-- The eleven coefficients are in the same order as the three rows of rhs. -/
def AllZero (c M t : ℝ) (z : High) : Prop :=
  (xM2 c M t z = 0 ∧ xM1 c M t z = 0 ∧ x00 c M t z = 0 ∧
    x10 c M t z = 0 ∧ x01 c M t z = 0) ∧
  (z00 c M t z = 0 ∧ z10 c M t z = 0 ∧ z01 c M t z = 0) ∧
  (y00 c M t z = 0 ∧ y10 c M t z = 0 ∧ y01 c M t z = 0)

theorem seven_of_zero {c M t : ℝ} {z : High} (hc : 0 < c) (hm : 0 < M)
    (all : AllZero c M t z) : Seven c M t z := by
  intro q
  obtain ⟨⟨a,b,d,f,_⟩,⟨g,h,_⟩,⟨_,_,i⟩⟩ := all
  rw [row_num0 c M t z q] at a
  rw [row_num1 c M t z q] at b
  rw [row_num2 c M t z q] at g
  rw [row_num3 c M t z q] at d
  rw [row_num4 c M t z q] at i
  rw [row_num5 c M t z q] at h
  rw [row_num6 c M t z q] at f
  exact ⟨(div_eq_zero_iff.mp a).resolve_right (by positivity),
    (div_eq_zero_iff.mp b).resolve_right (by positivity),
    (div_eq_zero_iff.mp g).resolve_right (by positivity),
    (div_eq_zero_iff.mp d).resolve_right (by positivity),
    (div_eq_zero_iff.mp i).resolve_right (by positivity),
    (div_eq_zero_iff.mp h).resolve_right (by positivity),
    (div_eq_zero_iff.mp f).resolve_right (by positivity)⟩

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem separate_all (pin : Pivot.PinneyCase m) (z : High) :
    (∀ s j, j ≤ 3 →
      rhs (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z (Pivot.X m s) (Pivot.Y m s) j = 0) ↔
    AllZero (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z := by
  let c := Pivot.c m
  let M := Pivot.M m
  let t := Pivot.t₀ m
  constructor
  · intro h
    have x := Cubic.separate pin (xM2 c M t z) (xM1 c M t z) (x00 c M t z)
      (x10 c M t z) (x01 c M t z) (fun s => h s 0 (by decide))
    have zrow := Cubic.separate pin 0 0 (z00 c M t z) (z10 c M t z) (z01 c M t z) (by
      intro s
      simpa only [zero_div,zero_add,rhs] using h s 2 (by decide))
    have y := Cubic.separate pin 0 0 (y00 c M t z) (y10 c M t z) (y01 c M t z) (by
      intro s
      simpa only [zero_div,zero_add,rhs] using h s 3 le_rfl)
    exact ⟨x,zrow.2.2,y.2.2⟩
  · rintro ⟨⟨a,b,d,e,f⟩,⟨g,h,i⟩,⟨r,t1,w⟩⟩ s j hj
    interval_cases j <;> simp only [rhs,a,b,d,e,f,g,h,i,r,t1,w,mul_zero,zero_div,zero_add]

theorem extract (pin : Pivot.PinneyCase m) (z : High)
    (h : ∀ s j, j ≤ 3 →
      rhs (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z (Pivot.X m s) (Pivot.Y m s) j = 0) :
    Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z := by
  obtain ⟨hc,hm⟩ := pin.signs
  exact seven_of_zero hc (by linarith) ((separate_all pin z).mp h)

end QSR.Integration.Ord.Lead.Perm.Body.Four

