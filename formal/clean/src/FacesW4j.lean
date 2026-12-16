import SeedsW4j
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

variable {R : Subring K} {σ : ℕ → K}
variable {p α β l q₀ j k n₀ : ℝ} {i : ℂ}

theorem Slow.const (s : Seeds O M r A E R) (z : ℂ) :
    Slow R r A E (algebraMap ℂ K z) := by
  refine ⟨s.const z,?_⟩
  rw [Derivation.map_algebraMap,mul_zero];exact Next.zero R A E

theorem Slow.add (a : Slow R r A E x) (b : Slow R r A E y) :
    Slow R r A E (x+y) := by
  refine ⟨R.add_mem a.1 b.1,?_⟩
  rw [map_add,mul_add];exact a.2.add b.2

theorem Slow.mul (a : Slow R r A E x) (b : Slow R r A E y) :
    Slow R r A E (x*y) := by
  refine ⟨R.mul_mem a.1 b.1,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    show r*(x*δ y+y*δ x) = r*δ x*y + r*δ y*x by ring]
  exact (a.2.mul b.1).add (b.2.mul a.1)

theorem Table.slow (s : Table O M r σ R) (eq : Rates σ r)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion α)
    (hb : σ 3 = realInclusion β) (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q₀)
    (h₀ : σ 6 = realInclusion j) (h₁ : σ 7 = realInclusion k) (h₂ : σ 8 = realInclusion n₀)
    (p : ℝ) : Slow R r (σ 9) (base σ) (Drift4d.quadE σ (realInclusion p)) := by
  have dw : Slow R r (σ 9) (base σ) (σ 11) :=
    ⟨s.mw,0,R.zero_mem,_,s.md,by rw [eq.w]; ring⟩
  rw [Drift4d.quadLink hi ha hb hl hq h₀ h₁ h₂]
  simp only [Test,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
  exact (Slow.const s.seeds _).add (dw.mul ((Slow.const s.seeds _).add
    (dw.mul (Slow.const s.seeds _))))

theorem actualSetup (s : Table O M r σ R) (sys : Drift4d.System O M r σ)
    (cut : Drift4d.Cutoff O M r) (c : Base139 O σ) :
    Setup O M r (σ 9) (base σ) (σ 10) R := by
  obtain ⟨_,eq,cl,_,_,_,_,_,_,_,_,_,_,_,a,w,y,_,_,ny,_,_,hy,_⟩ := sys
  obtain ⟨ne,se⟩ := scale_base c
  exact ⟨s.regular cl.co c.ng eq,cl,cut,c.sa,se,c.ng,ne,fun z => ny (hy.unique z)⟩

/-- First congruence, in the actual coefficient ring. -/
def Test₃ (R : Subring K) (σ : ℕ → K) (p : ℝ) : Prop :=
  ∃ u∈R, ∃ v∈R, (base σ)^3*Drift4d.quadE σ (realInclusion p)=σ 9*u+(base σ)^4*v

/-- Last congruences after the slice, with Y absorbed in d = σ 10.
The sign of σ 0 is opposite to the i used in SWIFT. -/
def Test₄ (R : Subring K) (σ : ℕ → K) (p : ℝ) : Prop :=
  let A := σ 9
  let E := base σ
  let d := σ 10
  ∃ u∈R, ∃ v∈R, ∃ z∈R,
    (p=1 ∧ E^4*d = A*d*u+A*E^4*v+E^5*z) ∨
    (p=0 ∧ E^4*d*99+A*E*(4*σ 0) = A*d*u+A*E^2*v+E^5*z)

theorem reject₄ (s : Table O M r σ R) (h : Setup O M r (σ 9) (base σ) (σ 10) R)
    (hi : σ 0 = algebraMap ℂ K i) (sq : i^2 = -1) (test : Test₄ R σ p) : False := by
  letI : CharZero (ResidueField O) := h.c.co.characteristic
  have si : i ≠ 0 := by intro f;rw [f] at sq;norm_num at sq
  obtain ⟨u,hu,v,hv,z,hz,(d|d)⟩ := test
  · have slow : Slow R r (σ 9) (base σ) 1 :=
      by simpa only [map_one] using Slow.const s.seeds 1
    have zero := h.one (a:=1) ⟨slow,u,hu,v,hv,z,hz,by rw [mul_one];exact d.2⟩
    exact one_ne_zero ((Reduces.one O).unique zero)
  · have slow : Slow R r (σ 9) (base σ) 99 :=
      by simpa only [map_ofNat] using Slow.const s.seeds 99
    have aux : Slow R r (σ 9) (base σ) (4*σ 0) := by
      rw [hi]
      simpa only [map_mul,map_ofNat] using Slow.const s.seeds (4*i)
    rcases h.zero (a:=99) (b:=4*σ 0) ⟨slow,aux,u,hu,v,hv,z,hz,d.2⟩ with e|e
    · have u := (coef136 h.c.co 99)
      push_cast at u
      have zero := u.unique e
      norm_num at zero
    · rw [hi,← map_ofNat (algebraMap ℂ K) 4,←map_mul] at e
      exact ((map_ne_zero (putConstant h.c.co)).mpr (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) si))
        ((h.c.co.specialize _).unique e)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

