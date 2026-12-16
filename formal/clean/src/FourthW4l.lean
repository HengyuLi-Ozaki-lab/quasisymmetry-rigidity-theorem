import ClosedW4l
import JumpW4h
import FacesW4j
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

variable {R : Subring K} {k u v : K} {j : ResidueField O}

theorem Setup.mode4 (h : Setup O M r A E Y R)
    (slow : Slow R r A E a) (hu : u∈R)
    (mk : k∈M) (dk : δ k=0) (rk : Reduces O k j) (nj : j≠0)
    (rest : Tiny134 O (E^4) (k*(E^4*a)-A*u)) : Reduces O a 0 := by
  have n := pow_ne_zero 4 h.ne
  have t := bounded_self O (E^4)
  have me : E^4∈M := pow_mem (h.g.inside _ h.g.re.1) 4
  have rem := h.g.remove h.c h.cut h.sa n me (l:=4) h.g.ra
    (show (0:ℤ)+↑(4:ℕ) ≤ 4 by decide) (smallW4a h.sa t)
  have f := rem u hu
  have p : Quiet O M r (E^4) 4 (k*(E^4*a)) := by
    have g := (Quiet.small (q:=4) (r:=r)
      (sub_mem (mul_mem mk (mul_mem me (h.g.inside _ slow.1))) f.mem) rest).add h.c f
    rwa [sub_add_cancel] at g
  have s : Tiny134 O (E^4) (hop r 4 (E^4*a)) :=
    h.g.signal h.sa h.se (h.g.re.pow 4) t slow.1 slow.2
  have w : hop r 4 (k*(E^4*a)) = k*hop r 4 (E^4*a) := by
    unfold hop
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dk]
    ring
  apply tiny_only n
  exact (p.tiny h.c (le_refl 4) (by rw [w];exact s.mul (as_member rk))).cancel rk nj

theorem regroup4 {L : K}
    (na : A≠0) (ne : E≠0) (se : Reduces O E 0) (ov : v∈O)
    (rd : Reduces O Y j) (nj : j≠0) (small : Reduces O L 0)
    (sig : E^4*x+E^5*(A^2*Y^2*v)=A^3*Y^2*u)
    (read : x/A^2=k*Y^2*a-L) :
    Tiny134 O (E^4) (k*(E^4*a)-A*u) := by
  have nd := rd.nonzero nj
  have ex : x=A^2*(k*Y^2*a-L) := by rw [← read,mul_div_cancel₀ _ (pow_ne_zero 2 na)]
  have e : k*(E^4*a)-A*u = E^4*(L/Y^2-E*v) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 na) (pow_ne_zero 2 nd))
    rw [ex] at sig
    rw [mul_sub (A^2*Y^2),show A^2*Y^2*(A*u)=A^3*Y^2*u by ring,← sig]
    field_simp
    ring
  unfold Tiny134
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero 4 ne)]
  simpa only [zero_div,zero_mul,sub_zero] using
    (small.div (rd.pow 2) (pow_ne_zero 2 nj)).sub (se.mul (Reduces.self (⟨_,ov⟩ : O)))

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

