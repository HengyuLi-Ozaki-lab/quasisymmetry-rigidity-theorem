import PinBound

/-! Dense low-degree-first Horner tables. The widths overestimate
degrees by one for nonempty lists. -/
noncomputable section
namespace QSR.PinCert
open Polynomial

def hw : List ℤ → ℕ
  | [] => 0
  | a::as => a.natAbs + hw as

def xw : List (List ℤ) → ℕ
  | [] => 0
  | a::as => hw a + xw as

def mass : P → ℕ
  | [] => 0
  | a::as => xw a + mass as

def depth : List (List ℤ) → ℕ
  | [] => 0
  | a::as => max a.length (depth as)

def hd : P → ℕ
  | [] => 0
  | a::as => max (depth a) (hd as)

def xd : P → ℕ
  | [] => 0
  | a::as => max a.length (xd as)

def he (h : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::as => a + h*he h as

def xe (h x : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | a::as => he h a + x*xe h x as

def ev (h x y : ℝ) : P → ℝ
  | [] => 0
  | a::as => xe h x a + y*ev h x y as

theorem he_aeval (h : ℝ) (p : List ℤ) : he h p = aeval h (Pin.integral p) := by
  induction p with
  | nil => simp [he,Pin.integral]
  | cons a p ih => simp [he,Pin.integral,ih]

variable (b W V : ℕ) (h x y : ℝ)
theorem const_rep (a : ℤ) :
    Rep b W V h x y 0 0 a.natAbs a (a:ℝ) := by
  simpa using (Rep.term (b:=b) (W:=W) (V:=V) (h:=h) (x:=x) (y:=y) 0 0 0 a)
theorem he_rep (p : List ℤ) : Rep b W V h x y p.length 0 (hw p) (hr b p) (he h p) := by
  induction p with
  | nil => simpa [hr,he,hw] using const_rep b W V h x y 0
  | cons a p ih =>
    have H : Rep b W V h x y 1 0 1 b h := by
      simpa using (Rep.term (b:=b) (W:=W) (V:=V) (h:=h) (x:=x) (y:=y) 1 0 0 1)
    simpa [hr,he,hw,Nat.add_comm 1] using (const_rep b W V h x y a).add (H.mul ih)
theorem xe_rep (p : List (List ℤ)) :
    Rep b W V h x y (depth p) p.length (xw p) (xr b ((b:ℤ)^W) p) (xe h x p) := by
  induction p with
  | nil => simpa [depth,xr,xe,xw] using const_rep b W V h x y 0
  | cons a p ih =>
    have X : Rep b W V h x y 0 1 1 ((b:ℤ)^W) x := by
      simpa using (Rep.term (b:=b) (W:=W) (V:=V) (h:=h) (x:=x) (y:=y) 0 1 0 1)
    simpa [depth,xr,xe,xw,Nat.add_comm 1] using (he_rep b W V h x y a).add (X.mul ih)
theorem ev_rep (p : P) :
    Rep b W V h x y (hd p) (xd p) (mass p) (yr b ((b:ℤ)^W) ((b:ℤ)^(W*V)) p) (ev h x y p) := by
  induction p with
  | nil => simpa [hd,xd,mass,yr,ev] using const_rep b W V h x y 0
  | cons a p ih =>
    have Y : Rep b W V h x y 0 0 1 ((b:ℤ)^(W*V)) y := by
      simpa using (Rep.term (b:=b) (W:=W) (V:=V) (h:=h) (x:=x) (y:=y) 0 0 1 1)
    simpa [hd,xd,mass,yr,ev] using (xe_rep b W V h x y a).add (Y.mul ih)

theorem pack_rep (n : ℕ) (p : P) :
    Rep (2^n) W V h x y (hd p) (xd p) (mass p) (pack n W V p) (ev h x y p) := by
  simpa [pack,Int.ofNat_eq_natCast,pow_mul] using ev_rep (2^n) W V h x y p

def width (m : P → ℕ) (A B U D F G R : P) :=
  max (m F + max (m A + m U) (m B + m D)) (m G + m R)

def combine {α : Type} [Add α] [Mul α] (m : P → α) (A B U D F G R : P) :=
  m F * (m A * m U + m B * m D) + m G * m R

def Checked (n w v : ℕ) (A B U D F G R : P) : Prop :=
  width hd A B U D F G R < w ∧
  width xd A B U D F G R < v ∧
  combine mass A B U D F G R < 2^n ∧
  combine (pack n w v) A B U D F G R = 0

theorem Checked.certify {n w v : ℕ} {A B U D F G R : P}
    (cert : Checked n w v A B U D F G R) (h x y : ℝ)
    (ha : ev h x y A = 0) (hb : ev h x y B = 0)
    (gn : ev h x y G ≠ 0) : ev h x y R = 0 := by
  have rep := pack_rep w v h x y n
  have data := ((rep F).mul (((rep A).mul (rep U)).add ((rep B).mul (rep D)))).add ((rep G).mul (rep R))
  have z := data.zero cert.1 cert.2.1 cert.2.2.1 cert.2.2.2
  rw [ha,hb,zero_mul,zero_mul,zero_add,mul_zero,zero_add] at z
  exact (mul_eq_zero.mp z).resolve_left gn

end QSR.PinCert
