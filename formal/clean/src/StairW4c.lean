import BandsW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

structure Frame (O : ValuationSubring K) (M : IntermediateField ℂ K) (r E u : K) : Prop
    extends Clock O M r where
  me : E ∈ M
  oe : E ∈ O
  nu : u ≠ 0
  bu : Band O M r E u
  be : Bound O M r E u (r*δ E/E)
  modeE : ModeW4b O r 1 E
  modeU : ModeW4b O r 0 u
  iu : u⁻¹ ∈ O

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

theorem Band.sweep (a : Band O M r E x) (c : Clock O M r) :
    Sweep r (fun z => z ∈ M ∧ z/E ∈ O) x := by
  induction a with
  | term n mx _ e => exact .step n (.endpt ⟨c.sh_mem n mx,e⟩)
  | plus _ _ ih jh =>
    apply ih.plus jh
    · exact fun n z h => ⟨c.sh_mem n h.1,c.sh_ord n h.1 h.2⟩
    · exact fun w z a b => ⟨add_mem a.1 b.1,by rw [add_div];exact O.add_mem _ _ a.2 b.2⟩

theorem Bound.step (a : Bound O M r E u (x/E)) (c : Frame O M r E u)
    (n : ℕ) : Bound O M r E u (sh r n x/E) := by
  have d := a.deriv c.toClock c.oe c.modeE.2 c.bu c.nu
  have b := d.add ((c.be.add (Band.num (n:ℤ)).bound c.bu).mul a) c.bu
  convert b using 1
  simp only [sh,Derivation.leibniz_div,smul_eq_mul,Int.cast_natCast]
  field_simp [c.modeE.2]
  ring

noncomputable def Top (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r E u x : K) : Prop := Bound O M r E u (x/E)

theorem sweep_plus (a : Sweep r (Top O M r E u) x)
    (b : Sweep r (Top O M r E u) y) (c : Frame O M r E u) :
    Sweep r (Top O M r E u) (x+y) := by
  apply a.plus b
  · exact fun n _ h => Bound.step h c n
  · intro w z p q
    unfold Top
    rw [add_div]
    exact Bound.add p q c.bu

inductive Strong (O : ValuationSubring K) (M : IntermediateField ℂ K) (r E u : K) : K → Prop
| term {x} (n : ℕ) (b : Band O M r E x)
    (err : Bound O M r E u (sh r n x/E)) : Strong O M r E u x
| plus {x y} (a : Strong O M r E u x) (b : Strong O M r E u y) : Strong O M r E u (x+y)

theorem Strong.band (a : Strong O M r E u x) : Band O M r E x := by
  induction a with
  | term _ b _ => exact b
  | plus _ _ ih jh => exact ih.plus jh

theorem Strong.mul (a : Strong O M r E u x) (b : Strong O M r E u y)
    (c : Frame O M r E u) : Strong O M r E u (x*y) := by
  induction a with
  | plus _ _ ih jh => rw [add_mul];exact ih.plus jh
  | @term x n bx ex =>
    induction b with
    | plus _ _ ih jh => rw [mul_add];exact ih.plus jh
    | @term y k by₀ ey =>
      apply Strong.term (n+k) (bx.mul by₀)
      rw [sh_mul,add_div,mul_div_right_comm,mul_div_assoc x]
      exact (ex.mul by₀.bound).add (bx.bound.mul ey) c.bu

theorem Strong.sweep (a : Strong O M r E u x) (c : Frame O M r E u) :
    Sweep r (Top O M r E u) x := by
  induction a with
  | term n _ e => exact .step n (.endpt e)
  | plus _ _ ih jh => exact sweep_plus ih jh c


end Transport4c
end QSR.Integration.Ord.AxisField.Lower

