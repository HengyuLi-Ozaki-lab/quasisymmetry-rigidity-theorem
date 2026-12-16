import LongCore36

/-! Filter the endpoint and both middle products. The cubic current
convolution can include quadratic velocity, but its tangential component
alone pairs with the axis vector. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Long
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged LowerWeight
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def N := numerator (domainParams h r) 3 (P h r) ()
def Vel := restrict 3 (arc (domainParams h r) (P h r) ())

private theorem fst_sum (s : Finset ℕ) {p : ℕ → Vec K}
    (hp : ∀ i ∈ s, f.W 1 (p i).1) : f.W 1 (∑ i ∈ s, p i).1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .of_mem (zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

private theorem dt_two (a : Quad h r f) (i : ℕ) (hi : i ≤ 2) :
    f.W 1 (diff (P h r () 2 i)).1 := by
  apply f.first_weight
  change atY (q h r).t i () ∈ _
  rw [atY,dif_pos (show i < 2+1 by omega)]
  exact a.t _

theorem endpoint (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s)) (i : ℕ) :
    f.W 1 (N h r 3 i).1 := by
  have vel := velocity h r f cf a ds
  have w (n t : ℕ) : f.W 1 (Vel h r n t).1 := by
    by_cases low : n < 2
    · have e := (vel n t).1
      rw [cap,if_pos low] at e
      exact e.up (by decide)
    by_cases middle : n < 3 ∧ t ≤ n
    · have n2 : n = 2 := by omega
      subst n
      have b := (arc_two h r f cf a t middle.2).1.add (dt_two h r f a t middle.2)
      rw [Prod.fst_sub,sub_add_cancel] at b
      exact b
    rw [Vel,restrict,if_neg middle]
    exact .of_mem (zero_mem _)
  have cur := base_mem h (domain_data h r).cur
  have ang : VecW f 1 (jterm (domainParams h r) (restrict 3 (P h r ())) 3 i) :=
    ((position h r f cf a).spin cf) 3 i
  change f.W 1 ((conv scale (current (domainParams h r)) (Vel h r) 3 i).1 +
    (jterm (domainParams h r) (restrict 3 (P h r ())) 3 i).1)
  refine Fiber.W.add ?_ ang.1
  unfold conv
  apply fst_sum
  intro n _
  apply fst_sum
  intro t _
  exact .left (cur n t) (w _ _)

theorem middle (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s))
    (i t : ℕ) (ht : t ≤ 2) {X Z : K}
    (hx : (N h r 1 i).2.1+(Vel h r 1 i).2.1 = X)
    (hz : (N h r 1 i).2.2+(Vel h r 1 i).2.2 = Z) :
    f.W 1 (mix (N h r) (Vel h r) i t -
      (δ (P h r () 2 t).2.1*X + δ (P h r () 2 t).2.2*Z)) := by
  have vel := velocity h r f cf a ds
  have w : VecW f 0 (Vel h r 1 i) := vel 1 i
  have u : VecW f 0 (N h r 1 i) := num h r f cf a ds 1 i
  have v : VecW f 1 (Vel h r 2 t - diff (P h r () 2 t)) := arc_two h r f cf a t ht
  have b : VecW f 1 (N h r 2 t - diff (P h r () 2 t)) := by
    have c := conv_two h f (base_mem h (domain_data h r).cur) (current_origin _) vel t
    have ang : VecW f 1 (jterm (domainParams h r) (restrict 3 (P h r ())) 2 t) :=
      ((position h r f cf a).spin cf) 2 t
    have z := ((c.up (show 0 ≤ 1 by decide)).add ang).add v
    unfold Vel at z
    unfold N numerator
    simp only [Pi.add_apply]
    convert z using 1
    abel
  have dt := dt_two h r f a t ht
  have all := ((u.inner v).add (b.inner w)).add ((u.1.mul dt).add (dt.mul w.1))
  rw [←hx,←hz]
  convert all using 1
  simp only [mix,dot,diff,Prod.fst_sub,Prod.snd_sub]
  ring

end QSR.Integration.Ord.AxisField.Third.Long
