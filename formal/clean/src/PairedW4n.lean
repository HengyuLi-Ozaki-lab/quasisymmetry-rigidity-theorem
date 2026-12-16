import CompareW4n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {R : Subring K} {u : K}

theorem Setup.one5 (h : Setup O M r A E Y R)
    (sa : Slow R r A E a) (hu : u∈R) (small : Tiny134 O (E^5) z)
    (eq : E^5*Y*a=A*Y*u+z) : Reduces O a 0 := by
  have n := pow_ne_zero 5 h.ne
  have t := bounded_self O (E^5)
  have oy := h.g.bounded _ h.g.ry.1
  have te : Tiny134 O (E^5) (A*Y*E^5) := by
    rw [mul_right_comm];exact tiny_right (smallW4a h.sa t) oy
  have rem := h.g.remove h.c h.cut h.sa n (pow_mem (h.g.inside _ h.g.re.1) 5)
    (l:=5) (h.g.ra.mul h.g.ry) (show (0:ℤ)+ -1+↑(5:ℕ) ≤ 4 by decide) te u hu
  have rate := (h.g.re.pow 5).mul h.g.ry
  have mz : z∈M := by
    rw [show z=E^5*Y*a-A*Y*u by rw [eq,add_sub_cancel_left]]
    exact sub_mem (h.g.inside _ (R.mul_mem rate.1 sa.1)) rem.mem
  have f := rem.add h.c (.small mz small)
  rw [←eq] at f
  have ratio : E^5*Y/E^5∈O := by rwa [mul_div_cancel_left₀ _ n]
  have sm := f.tiny h.c (show (4:ℤ)≤4 by decide)
    (h.g.signal h.sa h.se rate ratio sa.1 sa.2)
  rw [mul_assoc] at sm
  exact h.y_small (tiny_only n sm)

theorem Setup.paired5 (h : Setup O M r A E Y R)
    (nt : t ≠ 0) (mt : t∈M) (left : E^5/t∈O) (right : A*E^2/t∈O)
    (sa : Slow R r A E a) (sb : Slow R r A E b) (hu : u∈R)
    (small : Tiny134 O t z) (eq : E^5*Y*a + A*E^2*b=A*Y*u+z) :
    Tiny134 O t (E^5*Y*a) ∧ Tiny134 O t (A*E^2*b) := by
  have oy := h.g.bounded _ h.g.ry.1
  have tx : Tiny134 O t (A*E^3) := by
    rw [show A*E^3 = E*(A*E^2) by ring]
    exact smallW4a h.se right
  have te : Tiny134 O t (A*Y*E^3) := by
    rw [mul_right_comm];exact tiny_right tx oy
  have rem := h.g.remove h.c h.cut h.sa nt mt
    (l:=3) (h.g.ra.mul h.g.ry) (show (0:ℤ)+ -1+↑(3:ℕ) ≤ 2 by decide) te u hu
  have ratio : E^5*Y/t∈O := by
    rw [mul_comm,mul_div_assoc];exact O.mul_mem _ _ oy left
  have rx := (h.g.re.pow 5).mul h.g.ry
  have ry := h.g.ra.mul (h.g.re.pow 2)
  have mx := h.g.inside _ (R.mul_mem rx.1 sa.1)
  have my := h.g.inside _ (R.mul_mem ry.1 sb.1)
  have mz : z∈M := by
    rw [show z=E^5*Y*a + A*E^2*b-A*Y*u by rw [eq,add_sub_cancel_left]]
    exact sub_mem (add_mem mx my) rem.mem
  have f := rem.add h.c (.small mz small)
  rw [←eq] at f
  exact f.pair5 h.c mx my
    (h.g.signal h.sa h.se rx ratio sa.1 sa.2)
    (h.g.signal h.sa h.se ry right sb.1 sb.2)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

