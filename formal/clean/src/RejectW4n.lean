import TailW4n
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

theorem Setup.endZero5 (h : Setup O M r A E d R)
    (sa : SlowUnit O R r A E a) (sw : SlowUnit O R r A E w) (si : SlowUnit O R r A E i)
    (p : Reduces O P 0) (hu : u∈R) (hv : v∈R) (hz : z∈R) (ht : t∈R)
    (f : final0 a w d i P A E=A*d*u+E^6*v+A*E^3*z+A^2*E^2*t) : False := by
  have c : SlowUnit O R r A E 1584 := by
    simpa using intUnit5 (R:=R) (r:=r) (A:=A) (E:=E) h.c.co 1584 (by decide)
  have c' : SlowUnit O R r A E 64 := by
    simpa using intUnit5 (R:=R) (r:=r) (A:=A) (E:=E) h.c.co 64 (by decide)
  have k := (c.mul (sa.pow 4)).mul (sw.pow 2)
  have l := ((c'.mul si).mul (sa.pow 4)).mul (sw.pow 2)
  have m : 816*a^3*d*w-768*a^2*w^2∈R :=
    R.sub_mem (R.mul_mem (R.mul_mem (R.mul_mem (by exact_mod_cast natCast_mem R 816 : (816:K)∈R)
      (R.pow_mem sa.slow.1 3)) h.g.ry.1) sw.slow.1)
      (R.mul_mem (R.mul_mem (by exact_mod_cast natCast_mem R 768 : (768:K)∈R)
        (R.pow_mem sa.slow.1 2)) (R.pow_mem sw.slow.1 2))
  have m' : 64*i*a^3*w∈R :=
    R.mul_mem (R.mul_mem (R.mul_mem c'.slow.1 si.slow.1) (R.pow_mem sa.slow.1 3)) sw.slow.1
  have n : Next R A E (E*v) := ⟨0,R.zero_mem,v,hv,by ring⟩
  have n' : Next R A E (A*t+E*z) := ⟨t,ht,z,hz,rfl⟩
  apply (not_or.mpr ⟨k.nonzero,l.nonzero⟩)
  apply h.zero5 k.slow l.slow hu (h.tail5 (E^5) p m n) (h.tail5 (A*E^2) p m' n')
  unfold final0 at f
  linear_combination f

open Drift4d
variable {σ : ℕ → K} {p α : ℝ}

theorem reject5 {i : ℂ} {w : ResidueField O}
    (h : Setup O M r (σ 9) (base σ) (σ 10) (scaledRing σ))
    (tab : Table O M r σ (scaledRing σ))
    (_c : Base139 O σ) (sys : Drift4d.System O M r σ)
    (fit : Drift4d.Fits O σ (realInclusion p))
    (ha : σ 2 = realInclusion α) (hi : σ 0=algebraMap ℂ K i) (sq : i^2= -1)
    (hK : σ 5=3*σ 4) (hw : Reduces O (σ 11) w) (nw : w≠0)
    (_hp : p=0 ∨ p=1) (bad : Bad5 (scaledRing σ) σ p) : False := by
  have sa := tab.a5 sys ha
  have sw := tab.w5 sys hw nw
  have si := tab.i5 h.c.co hi sq
  have rp := proxP5 h.c.co sys fit ha hK hw
  obtain ⟨u,hu,v,hv,z,hz,t,ht,(e|e)⟩ := bad
  · rw [e.1,map_zero,mul_zero,sub_zero] at rp
    exact h.endZero5 sa sw si rp hu hv hz ht e.2
  · rw [e.1,map_one,mul_one] at rp
    exact h.endOne5 sa sw rp hu hv e.2

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

