import RegularTQ
import Series0av
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTQ
open FaceZ





open Normal0as
variable {I : IntermediateField ℂ K} {D : Derivation ℂ K K} {s x : K}

theorem divide_step (c : Clock I O s D) (ns : s≠0)
    (m : x∈I) (n : ℕ) (f : x/s^(n+1)∈O) :
    D x/s^n∈O := by
  have l := c.still _ (div_mem m (pow_mem c.ms (n+1))) f
  have e := congrArg D (div_mul_cancel₀ x (pow_ne_zero (n+1) ns))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,
    nsmul_eq_mul,Nat.succ_sub_one,c.ds,mul_one] at e
  have v := O.toSubring.add_mem (as_member l) (O.toSubring.mul_mem
    (natCast_mem O.toSubring (n+1)) f)
  rw [←e]
  convert v using 1
  rw [pow_succ]
  field_simp
  ring

theorem divide_many (c : Clock I O s D) (ns : s≠0) (m : x∈I)
    (n i : ℕ) (f : x/s^(n+i)∈O) : D^[i] x/s^n∈O := by
  induction i generalizing n with
  | zero => simpa only [Function.iterate_zero_apply,Nat.add_zero] using f
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply divide_step c ns (c.iter m i)
    apply ih
    rwa [show n+1+i=n+(i+1) by omega]

theorem vanish_jet {a : ℕ→ResidueField O} {n : ℕ}
    (c : Clock I O s D) (ns : s≠0) (m : x∈I)
    (f : x/s^n∈O) (g : Taylor0av.Jet O D x a)
    (i : ℕ) (hi : i<n) : a i=0 := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have d := divide_many c ns m (n-i) i (by rwa [Nat.sub_add_cancel hi.le])
  have z := CommonTM.tiny_quotient c.ts ns (Nat.sub_pos_of_lt hi) d
  exact (mul_eq_zero.mp ((g i).unique z)).resolve_left (Nat.cast_ne_zero.mpr i.factorial_pos.ne')

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
