import CompareW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {R : Subring K}

structure Setup (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r A E Y : K) (R : Subring K) : Prop where
  g : Regular O M r A E Y R
  c : Clock O M r
  cut : Drift4d.Cutoff O M r
  sa : Reduces O A 0
  se : Reduces O E 0
  na : A ≠ 0
  ne : E ≠ 0
  ny : ¬Reduces O Y 0

def Slow (R : Subring K) (r A E x : K) : Prop :=
  x∈R ∧ Next R A E (r*δ x)

def First (R : Subring K) (r A E a : K) : Prop :=
  Slow R r A E a ∧ ∃ u∈R, ∃ v∈R, E^3*a=A*u+E^4*v

def OneFace (R : Subring K) (r A E Y a : K) : Prop :=
  Slow R r A E a ∧ ∃ u∈R, ∃ v∈R, ∃ z∈R,
    E^4*Y*a=A*Y*u+A*E^4*v+E^5*z

def ZeroFace (R : Subring K) (r A E Y a b : K) : Prop :=
  Slow R r A E a ∧ Slow R r A E b ∧ ∃ u∈R, ∃ v∈R, ∃ z∈R,
    E^4*Y*a+A*E*b=A*Y*u+A*E^2*v+E^5*z

theorem Setup.drop (h : Setup O M r A E Y R)
    (q : ℤ) (rx : x∈R) (p : Tiny134 O t x) (rz : z∈R) :
    Quiet O M r t q (x*z) := h.g.negligible rx p z rz

theorem Setup.profile (h : Setup O M r A E Y R)
    (p : First R r A E a) : Reduces O a 0 := by
  obtain ⟨⟨ma,d⟩,u,hu,v,hv,eq⟩ := p
  have n := pow_ne_zero 3 h.ne
  have t := bounded_self O (E^3)
  have rem := h.g.remove h.c h.cut h.sa n (pow_mem (h.g.inside _ h.g.re.1) 3)
    (l:=3) h.g.ra (show (0:ℤ)+↑(3:ℕ) ≤ 3 by decide) (smallW4a h.sa t)
  have endp : Tiny134 O (E^3) (E^4) := by
    rw [pow_succ' E 3]
    exact smallW4a h.se t
  have f := (rem u hu).add h.c (h.drop 3 (R.pow_mem h.g.re.1 4) endp hv)
  rw [← eq] at f
  apply tiny_only n
  exact f.tiny h.c (show (3:ℤ)≤3 by decide)
    (h.g.signal h.sa h.se (h.g.re.pow 3) t ma d)

theorem Setup.y_small (h : Setup O M r A E Y R)
    (m : Reduces O (Y*a) 0) : Reduces O a 0 := by
  have s := Reduces.self (⟨_,h.g.bounded _ h.g.ry.1⟩ : O)
  have ny : residue O ⟨Y,h.g.bounded _ h.g.ry.1⟩ ≠ 0 :=
    fun p => h.ny (p ▸ s)
  have g := m.div s ny
  rwa [mul_div_cancel_left₀ _ (s.nonzero ny),zero_div] at g

theorem Setup.one (h : Setup O M r A E Y R)
    (p : OneFace R r A E Y a) : Reduces O a 0 := by
  obtain ⟨⟨ma,d⟩,u,hu,v,hv,z,hz,eq⟩ := p
  have n := pow_ne_zero 4 h.ne
  have t := bounded_self O (E^4)
  have oy := h.g.bounded _ h.g.ry.1
  have tx := smallW4a h.sa t
  have te : Tiny134 O (E^4) (A*Y*E^4) := by
    rw [mul_right_comm];exact tiny_right tx oy
  have rem := h.g.remove h.c h.cut h.sa n (pow_mem (h.g.inside _ h.g.re.1) 4)
    (l:=4) (h.g.ra.mul h.g.ry) (show (0:ℤ)+ -1+↑(4:ℕ) ≤ 3 by decide) te
  have endp : Tiny134 O (E^4) (E^5) := by
    rw [pow_succ' E 4]
    exact smallW4a h.se t
  have f := ((rem u hu).add h.c (h.drop 3 (R.mul_mem h.g.ra.1 (R.pow_mem h.g.re.1 4)) tx hv)).add
    h.c (h.drop 3 (R.pow_mem h.g.re.1 5) endp hz)
  rw [← eq] at f
  have ratio : E^4*Y/E^4∈O := by rwa [mul_div_cancel_left₀ _ n]
  have sm := f.tiny h.c (show (3:ℤ)≤3 by decide)
    (h.g.signal h.sa h.se ((h.g.re.pow 4).mul h.g.ry) ratio ma d)
  rw [mul_assoc] at sm
  exact h.y_small (tiny_only n sm)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

