import UnitW4n
import BadW4n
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

variable {R : Subring K} {P u v w d i : K}

theorem intUnit5 (co : ConstantsIn O) (k : ℤ) (nk : k≠0) : SlowUnit O R r A E (k:K) := by
  letI : CharZero (ResidueField O) := co.characteristic
  refine ⟨⟨intCast_mem R k,?_⟩,(k:ResidueField O),by exact_mod_cast nk,coef136 co k⟩
  rw [Derivation.map_intCast,mul_zero];exact Next.zero _ _ _

theorem Setup.tail5 (h : Setup O M r A E d R) (s : K)
    (p : Reduces O P 0) (m : x∈R) (n : Next R A E y) :
    Tiny134 O s (s*(y+P*x)) := by
  have small : Reduces O (y+P*x) 0 := by
    simpa only [zero_mul,zero_add] using
      (h.g.vanish h.sa h.se n).add (p.mul (Reduces.self (⟨_,h.g.bounded _ m⟩ : O)))
  rw [mul_comm]; exact smallW4a small (bounded_self O s)

theorem Setup.endOne5 (h : Setup O M r A E d R)
    (sa : SlowUnit O R r A E a) (sw : SlowUnit O R r A E w)
    (p : Reduces O (P-a*w) 0) (hu : u∈R) (hv : v∈R)
    (f : final1 a w d P E=A*d*u+E^6*v) : False := by
  have c : SlowUnit O R r A E (-2880) := by
    simpa using intUnit5 (R:=R) (r:=r) (A:=A) (E:=E) h.c.co (-2880) (by decide)
  have k := (c.mul (sa.pow 4)).mul (sw.pow 2)
  have m : 960*a^3*d*w∈R :=
    R.mul_mem (R.mul_mem (R.mul_mem (by exact_mod_cast natCast_mem R 960 : (960:K)∈R)
      (R.pow_mem sa.slow.1 3)) h.g.ry.1) sw.slow.1
  have n : Next R A E (E*v) := ⟨0,R.zero_mem,v,hv,by ring⟩
  apply k.nonzero
  apply h.one5 k.slow hu (h.tail5 (E^5) p m n)
  rw [show A*d*u+E^5*(E*v+(P-a*w)*(960*a^3*d*w)) =
      (A*d*u+E^6*v)+E^5*((P-a*w)*(960*a^3*d*w)) by ring,←f]
  unfold final1
  ring

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

