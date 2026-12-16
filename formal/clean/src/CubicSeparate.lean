import CubicTable

/-! Clearing and separating the two finite Laurent expansions.
Only positivity of the first conic coordinate and polynomial independence
are used. No pointwise division by the second coordinate is needed. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Cubic
open QSR.Target QSR.LocalJet

def Vanish {Ω : Set V} {B : Target.Field} {Ψ : Scalar} (m : Mark Ω B Ψ) (q : Params) : Prop :=
  ∀ s, ry (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q (Pivot.X m s) (Pivot.Y m s) = 0 ∧
       rx (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q (Pivot.X m s) (Pivot.Y m s) = 0

def ZeroRows (c M t : ℝ) (q : Params) : Prop :=
  Y00 c M t q = 0 ∧ Y01 c M t q = 0 ∧ Y10 c M t q = 0 ∧
  Xm2 c M t q = 0 ∧ Xm1 c M t q = 0 ∧ X00 c M t q = 0 ∧
  X01 c M t q = 0 ∧ X10 c M t q = 0

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Separation for every expansion of the form used in the third-order test. -/
theorem separate (pin : Pivot.PinneyCase m) (a b c d e : ℝ)
    (h : ∀ s, a/(Pivot.X m s)^2 + b/Pivot.X m s + c +
      Pivot.X m s*d + Pivot.Y m s*e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let L := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X^2 + Polynomial.C d * Polynomial.X^3
  let N := Polynomial.C e * Polynomial.X^2
  have rel (s : ℝ) :
      L.eval (Pivot.X m s) + Pivot.Y m s * N.eval (Pivot.X m s) = 0 := by
    have hu := (pin.laws s).1.ne'
    rw [show L.eval (Pivot.X m s) + Pivot.Y m s * N.eval (Pivot.X m s) =
      (Pivot.X m s)^2 * (a/(Pivot.X m s)^2 + b/Pivot.X m s + c +
        Pivot.X m s*d + Pivot.Y m s*e) from ?_, h s, mul_zero]
    simp only [L,N,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_pow]
    field_simp
    ring
  obtain ⟨hl,hn⟩ := pin.independent L N rel
  have he : e = 0 := by simpa [N] using congrArg (Polynomial.eval (1:ℝ)) hn
  have ha : a = 0 := by simpa [L] using congrArg (Polynomial.eval (0:ℝ)) hl
  have v1 := congrArg (Polynomial.eval (1:ℝ)) hl
  have vm := congrArg (Polynomial.eval (-1:ℝ)) hl
  have v2 := congrArg (Polynomial.eval (2:ℝ)) hl
  norm_num [L,ha] at v1 vm v2
  exact ⟨ha, by linarith, by linarith, by linarith, he⟩

theorem separate_rows (pin : Pivot.PinneyCase m) (q : Params) :
    Vanish m q ↔ ZeroRows (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q := by
  let c := Pivot.c m
  let M := Pivot.M m
  let t := Pivot.t₀ m
  constructor
  · intro h
    have Y := separate pin 0 0 (Y00 c M t q) (Y10 c M t q) (Y01 c M t q) (by
      intro s
      simpa only [zero_div,zero_add,ry] using (h s).1)
    have X := separate pin (Xm2 c M t q) (Xm1 c M t q) (X00 c M t q)
      (X10 c M t q) (X01 c M t q) (fun s => (h s).2)
    obtain ⟨_,_,y0,y1,yv⟩ := Y
    obtain ⟨w,z,x0,x1,xv⟩ := X
    exact ⟨y0,yv,y1,w,z,x0,xv,x1⟩
  · rintro ⟨y0,yv,y1,w,z,x0,xv,x1⟩ s
    simp only [ry,rx,y0,yv,y1,w,z,x0,xv,x1,mul_zero,zero_div,zero_add,and_self]

end QSR.Integration.Ord.Lead.Perm.Cubic
