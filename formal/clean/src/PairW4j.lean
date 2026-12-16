import ProfileW4j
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

theorem Setup.paired (h : Setup O M r A E Y R)
    (nt : t ≠ 0) (mt : t∈M) (left : E^4/t∈O) (right : A*E/t∈O)
    (p : ZeroFace R r A E Y a b) :
    Tiny134 O t (E^4*Y*a) ∧ Tiny134 O t (A*E*b) := by
  obtain ⟨⟨ma,da⟩,⟨mb,db⟩,u,hu,v,hv,z,hz,eq⟩ := p
  have oy := h.g.bounded _ h.g.ry.1
  have tx : Tiny134 O t (A*E^2) := by
    rw [show A*E^2 = E*(A*E) by ring]
    exact smallW4a h.se right
  have te : Tiny134 O t (A*Y*E^2) := by
    rw [mul_right_comm];exact tiny_right tx oy
  have rem := h.g.remove h.c h.cut h.sa nt mt
    (l:=2) (h.g.ra.mul h.g.ry) (show (0:ℤ)+ -1+↑(2:ℕ) ≤ 1 by decide) te
  have endp : Tiny134 O t (E^5) := by
    rw [pow_succ' E 4]
    exact smallW4a h.se left
  have f := ((rem u hu).add h.c (h.drop 1 (R.mul_mem h.g.ra.1 (R.pow_mem h.g.re.1 2)) tx hv)).add
    h.c (h.drop 1 (R.pow_mem h.g.re.1 5) endp hz)
  rw [← eq] at f
  have ratio : E^4*Y/t∈O := by
    rw [mul_comm,mul_div_assoc];exact O.mul_mem _ _ oy left
  have mx := h.g.inside _ (R.mul_mem ((h.g.re.pow 4).mul h.g.ry).1 ma)
  have my := h.g.inside _ (R.mul_mem (h.g.ra.mul h.g.re).1 mb)
  exact f.pair h.c mx my
    (h.g.signal h.sa h.se ((h.g.re.pow 4).mul h.g.ry) ratio ma da)
    (h.g.signal h.sa h.se (h.g.ra.mul h.g.re) right mb db)

theorem Setup.zero (h : Setup O M r A E Y R)
    (p : ZeroFace R r A E Y a b) : Reduces O a 0 ∨ Reduces O b 0 := by
  have me := h.g.inside _ h.g.re.1
  rcases O.mem_or_inv_mem (A*E/E^4) with right | left
  · have n := pow_ne_zero 4 h.ne
    have small := (h.paired n (pow_mem me _) (bounded_self _ _) right p).1
    rw [mul_assoc] at small
    exact .inl (h.y_small (tiny_only n small))
  · rw [inv_div] at left
    have n := mul_ne_zero h.na h.ne
    exact .inr (tiny_only n (h.paired n (mul_mem (h.g.inside _ h.g.ra.1) me)
      left (bounded_self _ _) p).2)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

