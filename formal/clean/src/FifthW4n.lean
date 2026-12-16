import PairedW4n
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

theorem Setup.dual5 (h : Setup O M r A E Y R)
    (sa : Slow R r A E a) (sb : Slow R r A E b) (hu : u∈R)
    (small : ∀ t, E^5/t∈O → A*E^2/t∈O → Tiny134 O t z)
    (eq : E^5*Y*a + A*E^2*b=A*Y*u+z) : Reduces O a 0 ∨ Reduces O b 0 := by
  have me := h.g.inside _ h.g.re.1
  rcases O.mem_or_inv_mem (A*E^2/E^5) with right | left
  · have n := pow_ne_zero 5 h.ne
    have left := bounded_self O (E^5)
    have s := (h.paired5 n (pow_mem me _) left right sa sb hu (small _ left right) eq).1
    rw [mul_assoc] at s
    exact .inl (h.y_small (tiny_only n s))
  · rw [inv_div] at left
    have n := mul_ne_zero h.na (pow_ne_zero 2 h.ne)
    have right := bounded_self O (A*E^2)
    exact .inr (tiny_only n (h.paired5 n (mul_mem (h.g.inside _ h.g.ra.1) (pow_mem me 2))
      left right sa sb hu (small _ left right) eq).2)

theorem Setup.zero5 (h : Setup O M r A E Y R)
    (sa : Slow R r A E a) (sb : Slow R r A E b) (hu : u∈R)
    (sx : Tiny134 O (E^5) x) (sy : Tiny134 O (A*E^2) y)
    (eq : E^5*Y*a + A*E^2*b=A*Y*u+(x+y)) : Reduces O a 0 ∨ Reduces O b 0 := by
  refine h.dual5 sa sb hu ?_ eq
  intro t left right
  exact (enlargeTiny5 (pow_ne_zero 5 h.ne) sx left).add
    (enlargeTiny5 (mul_ne_zero h.na (pow_ne_zero 2 h.ne)) sy right)

theorem Setup.either5 (h : Setup O M r A E Y R)
    (sa : Slow R r A E a) (sb : Slow R r A E b) (hu : u∈R)
    (small : Tiny134 O (E^5) z ∨ Tiny134 O (A*E^2) z)
    (eq : E^5*Y*a + A*E^2*b=A*Y*u+z) : Reduces O a 0 ∨ Reduces O b 0 := by
  refine h.dual5 sa sb hu ?_ eq
  intro t left right
  rcases small with sx|sy
  · exact enlargeTiny5 (pow_ne_zero 5 h.ne) sx left
  · exact enlargeTiny5 (mul_ne_zero h.na (pow_ne_zero 2 h.ne)) sy right

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

