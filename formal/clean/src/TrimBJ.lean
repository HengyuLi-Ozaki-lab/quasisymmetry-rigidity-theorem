import TestGBJ
import TestBBJ
import TestCBJ
import TestFBJ
import MotionBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
variable {O : ValuationSubring K} {ρ θ : K} {σ : ℕ → K} {k n : ℕ} {f p q : Form65}

structure Short (O : ValuationSubring K) (σ : ℕ → K) (ρ θ : K) : Prop where
  g : Tiny134 O (θ^1*ρ^4) (shortG.eval σ)
  b : Tiny134 O (θ^1*ρ^6) (shortB.eval σ)
  c : Tiny134 O (θ^2*ρ^8) (shortC.eval σ)
  f : Tiny134 O (θ^2*ρ^9) (shortF.eval σ)

theorem order1 {ω : ℕ → K} (sq : ω 0^2= -1) (check : exactBF (jet f).base=true) :
    ∃ p : Polynomial K, ∀ t, f.eval (curve ω t)=t^1*p.eval t := by
  obtain ⟨r,h⟩ := expand ω f
  refine ⟨Polynomial.C ((jet f).lin.eval ω)+Polynomial.X*
    (Polynomial.C ((jet f).quad.eval ω)+Polynomial.X*r),?_⟩
  intro t
  rw [h,exact_eval sq check,pow_one]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,zero_add]

theorem Arc.trim [CharZero (ResidueField O)] (v : Arc O σ ρ θ)
    (m : Tiny134 O (θ^2*ρ^9) (p.eval σ)) (lo : n≤9)
    (test : check dblBB 9 0 n (subHW1j p q)=true)
    (ord : k=1 ∧ exactBF (jet (subHW1j p q)).base=true ∨ k=2 ∧ through1 (subHW1j p q)=true) :
    Tiny134 O (θ^k*ρ^n) (q.eval σ) := by
  obtain ⟨ω,h,rfl,z⟩ := v.chart
  have init := z θ (as_member v.st)
  have ek : k≤2 := by rcases ord with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have a : Tiny134 O (θ^k*ρ^n) (p.eval (curve ω θ)) := by
    obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le ek
    obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le lo
    rw [el,ej,pow_add,pow_add,mul_mul_mul_comm,mul_comm] at m
    exact m.drop (O.toSubring.mul_mem (O.pow_mem (as_member v.st) _) (O.pow_mem (as_member init.sr) _))
      (mul_ne_zero (pow_ne_zero _ v.nt) (pow_ne_zero _ init.nr))
  have h' : Tiny134 O (θ^k*ρ^n) ((subHW1j p q).eval (curve ω θ)) := by
    apply deflate (g:=fun t => (subHW1j p q).eval (curve ω t)) v.st v.nt
    · rcases ord with ⟨rfl,e⟩|⟨rfl,e⟩
      · exact order1 h e
      · exact order2 h e
    intro j _
    exact high (z _ (as_member (unitProbe v.st j))) test
  rw [subHW1j_eval] at h'
  exact a.right140 h'

theorem Rows.short (r : Rows O σ (θ^2*ρ^9)) (v : Arc O σ ρ θ) (c : Stage O (ρ^2) σ) :
    Short O σ ρ θ := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have ac : Tiny134 O (θ^2*ρ^9) (fullC.eval σ) := by
    rw [fullC,add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j]
    exact (r.c.mul (member131 c.mem cmC)).add
      ((r.g.mul (member131 c.mem cgC)).add (r.b.mul (member131 c.mem cbC)))
  have af : Tiny134 O (θ^2*ρ^9) (fullF.eval σ) := by
    rw [fullF,add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j]
    exact (r.f.mul (member131 c.mem cmF)).add
      ((r.g.mul (member131 c.mem cgF)).add (r.b.mul (member131 c.mem cbF)))
  exact ⟨v.trim (p:=fullG) r.g (by decide) highG (.inl ⟨rfl,orderG⟩),
    v.trim (p:=fullB) r.b (by decide) highB (.inl ⟨rfl,orderB⟩),
    v.trim ac (by decide) highC (.inr ⟨rfl,orderC⟩),
    v.trim af (by decide) highF (.inr ⟨rfl,orderF⟩)⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
