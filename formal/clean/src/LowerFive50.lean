import Assembly49

/-! The two pure-velocity top forms become incompatible after three
eliminations. Polynomials here are premises for the measured transfer.
DG denotes the derivative before passing to any leading class. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
variable {F : Type} [Field F]
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def RowP (e r i : F) : Prop :=
  5*e^2 - 7*e*r + i + r^2 = 0

def RowDP (e r i p : F) : Prop :=
  -20*e^3 + 41*e^2*r - 9*e*i - 16*e*r^2 + 3*i*r + p = 0

def RowDDP (e r i p q : F) : Prop :=
  100*e^4 - 264*e^3*r + 68*e^2*i + 171*e^2*r^2 - 56*e*i*r - 11*e*p -
    16*e*r^3 + 3*i^2 + 4*p*r + q = 0

def RowG (e r i p x y z : F) : Prop :=
  -170*e^4*x - 150*e^4*y - 60*e^4*z - 250*e^4 + 359*e^3*r*x + 318*e^3*r*y +
    123*e^3*r*z + 292*e^3*r - 69*e^2*i*x - 60*e^2*i*y - 27*e^2*i*z - 75*e^2*i -
    160*e^2*r^2*x - 144*e^2*r^2*y - 48*e^2*r^2*z + 40*e^2*r^2 +
    27*e*i*r*x + 24*e*i*r*y + 9*e*i*r*z - 24*e*i*r +
    7*e*p*x + 6*e*p*y + 3*e*p*z + 11*e*p + 6*e*r^3*x + 6*e*r^3*y - 24*e*r^3 +
    3*i^2 + 3*p*r = 0

def RowDG (e r i p q x y z : F) : Prop :=
  680*e^5*x + 600*e^5*y + 360*e^5*z + 2000*e^5 - 2097*e^4*r*x - 1854*e^4*r*y -
    975*e^4*r*z - 3544*e^4*r + 497*e^3*i*x + 438*e^3*i*y + 231*e^3*i*z +
    742*e^3*i + 1756*e^3*r^2*x + 1560*e^3*r^2*y + 684*e^3*r^2*z + 928*e^3*r^2 -
    554*e^2*i*r*x - 492*e^2*i*r*y - 204*e^2*i*r*z - 25*e^2*i*r -
    76*e^2*p*x - 66*e^2*p*y - 36*e^2*p*z - 130*e^2*p - 326*e^2*r^3*x -
    294*e^2*r^3*y - 96*e^2*r^3*z + 200*e^2*r^3 + 27*e*i^2*x + 24*e*i^2*y +
    9*e*i^2*z - 36*e*i^2 + 45*e*i*r^2*x + 42*e*i*r^2*y + 9*e*i*r^2*z -
    96*e*i*r^2 + 41*e*p*r*x + 36*e*p*r*y + 15*e*p*r*z - 14*e*p*r +
    7*e*q*x + 6*e*q*y + 3*e*q*z + 11*e*q + 9*i*p + 3*q*r = 0

variable {e r i p q x y z : F}

theorem solve_low (a : RowP e r i) (b : RowDP e r i p) :
    i = -5*e^2 + 7*e*r - r^2 ∧
    p = -25*e^3 + 37*e^2*r - 14*e*r^2 + 3*r^3 := by
  unfold RowP at a
  unfold RowDP at b
  have h : i = -5*e^2 + 7*e*r - r^2 := by linear_combination a
  rw [h] at b
  exact ⟨h,by linear_combination b⟩

variable [CharZero F]

theorem obstruction_g (a : RowP e r i) (b : RowDP e r i p) (g : RowG e r i p x y z) :
    4*r^4 - 17*e*r^3 + 27*e^2*r^2 + 3*e^3*r - 25*e^4 = 0 := by
  obtain ⟨hi,hp⟩ := solve_low a b
  unfold RowG at g
  rw [hi,hp] at g
  linear_combination g / 3

theorem obstruction_dg (a : RowP e r i) (b : RowDP e r i p)
    (c : RowDDP e r i p q) (g : RowDG e r i p q x y z) :
    24*r^5 - 147*e*r^4 + 352*e^2*r^3 - 480*e^3*r^2 + 420*e^4*r - 185*e^5 = 0 := by
  obtain ⟨hi,hp⟩ := solve_low a b
  unfold RowDDP at c
  rw [hi,hp] at c
  have hq : q = -110*e^4 + 225*e^3*r - 190*e^2*r^2 + 91*e*r^3 - 15*r^4 := by
    linear_combination c
  unfold RowDG at g
  rw [hi,hp,hq] at g
  linear_combination -g / 3

theorem impossible_zero (a : RowP 0 1 i) (b : RowDP 0 1 i p) (g : RowG 0 1 i p x y z) :
    False := by
  have h := obstruction_g a b g
  norm_num at h

theorem impossible_one (a : RowP 1 r i) (b : RowDP 1 r i p) (c : RowDDP 1 r i p q)
    (g : RowG 1 r i p x y z) (dg : RowDG 1 r i p q x y z) : False := by
  have h := obstruction_g a b g
  have j := obstruction_dg a b c dg
  have bad : (15243564640:F) = 0 := by
    linear_combination
      (2230751352*r^4 - 10609052871*r^3 + 18114192101*r^2 - 19575207115*r + 12005012765)*h +
      (-371791892*r^3 + 1071065681*r^2 - 1030148026*r - 1704696669)*j
  norm_num at bad

end QSR.Integration.Ord.AxisField.Lower
