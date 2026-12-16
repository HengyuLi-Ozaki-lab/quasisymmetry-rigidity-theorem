import Residue49

/-! Evaluate value and arclength derivative together. The derivative is
taken before scaling. Neither the weights nor the residues are differentiated. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

structure Scale (O : ValuationSubring K) where
  ε : K
  e : O
  w : O
  small : Reduces O ε 0

variable {O : ValuationSubring K}

def Packet (s : Scale O) (n l : ℕ) (x : K) (v d : ResidueField O) : Prop :=
  Reduces O (s.ε^n*(s.e:K)^l*x) v ∧
  Reduces O (s.ε^(n+1)*(s.e:K)^(l+1)*(s.w:K)*δ x) d

def Fit (h : Ready u m) (s : Scale O) (n l : ℕ) (f : m.interval → ℝ)
    (v d : ResidueField O) : Prop :=
  ∃ x : K, (realBridge h).rel f x ∧ Packet s n l x v d

namespace Fit
variable {h : Ready u m} {s : Scale O} {n l i j : ℕ}
  {f g : m.interval → ℝ} {v d b t : ResidueField O}

theorem const (h : Ready u m) (s : Scale O) (a : ConstantsIn O) (c : ℝ) :
    Fit h s 0 0 (fun _ => c) (putConstant a (c:ℂ)) 0 := by
  refine ⟨algebraMap ℂ K (c:ℂ),(realBridge h).base c,?_,?_⟩
  · simpa only [pow_zero,one_mul] using a.specialize (c:ℂ)
  · rw [δ.map_algebraMap,mul_zero]
    exact Reduces.zero _

theorem add (p : Fit h s n l f v d) (q : Fit h s n l g b t) :
    Fit h s n l (fun r => f r + g r) (v+b) (d+t) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  obtain ⟨y,py,q₀,q₁⟩ := q
  refine ⟨_,(realBridge h).add px py,?_,?_⟩
  · rw [mul_add]
    exact p₀.add q₀
  · rw [map_add,mul_add]
    exact p₁.add q₁

theorem sub (p : Fit h s n l f v d) (q : Fit h s n l g b t) :
    Fit h s n l (fun r => f r - g r) (v-b) (d-t) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  obtain ⟨y,py,q₀,q₁⟩ := q
  refine ⟨_,(realBridge h).sub px py,?_,?_⟩
  · rw [mul_sub]
    exact p₀.sub q₀
  · rw [map_sub,mul_sub]
    exact p₁.sub q₁

theorem neg (p : Fit h s n l f v d) :
    Fit h s n l (fun r => -f r) (-v) (-d) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  refine ⟨_,(realBridge h).neg px,?_,?_⟩
  · rw [mul_neg]
    exact p₀.neg
  · rw [map_neg,mul_neg]
    exact p₁.neg

theorem mul (p : Fit h s n l f v d) (q : Fit h s i j g b t) :
    Fit h s (n+i) (l+j) (fun r => f r * g r) (v*b) (d*b+v*t) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  obtain ⟨y,py,q₀,q₁⟩ := q
  refine ⟨_,(realBridge h).mul px py,?_,?_⟩
  · convert p₀.mul q₀ using 1
    simp only [pow_add]
    ring
  · convert (p₁.mul q₀).add (p₀.mul q₁) using 1
    simp only [Derivation.leibniz,smul_eq_mul,pow_add]
    ring

theorem div (p : Fit h s n l f v d) (q : Fit h s 0 0 g b t)
    (nz : ∀ r, g r ≠ 0) (hb : b ≠ 0) :
    Fit h s n l (fun r => f r / g r) (v/b) ((d*b-v*t)/b^2) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  obtain ⟨y,py,q₀,q₁⟩ := q
  simp only [pow_zero,one_mul] at q₀
  refine ⟨_,(realBridge h).div px py nz,?_,?_⟩
  · rw [← mul_div_assoc]
    exact p₀.div q₀ hb
  · convert ((p₁.mul q₀).sub (p₀.mul q₁)).div (q₀.pow 2) (pow_ne_zero _ hb) using 1
    rw [deriv_div δ x y (q₀.nonzero hb)]
    simp only [pow_add,div_eq_mul_inv]
    ring

theorem raise (p : Fit h s n l f v d) (i j : ℕ) :
    Fit h s (n+i) (l+j) f (0^i * residue O s.e ^ j * v) (0^i * residue O s.e ^ j * d) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  have z := (s.small.pow i).mul ((Reduces.self s.e).pow j)
  refine ⟨_,px,?_,?_⟩
  · convert z.mul p₀ using 1
    simp only [pow_add]
    ring
  · convert z.mul p₁ using 1
    simp only [pow_add]
    ring

theorem pow (p : Fit h s n l f v d) (i : ℕ) :
    Fit h s (n*i) (l*i) (fun r => f r ^ i) (v^i) (i*v^(i-1)*d) := by
  obtain ⟨x,px,p₀,p₁⟩ := p
  have a : (realBridge h).rel (fun r => f r ^ i) (x^i) := by
    induction i with
    | zero =>
      simp only [pow_zero]
      simpa only [map_one] using (realBridge h).base 1
    | succ i ih =>
      simp only [pow_succ]
      exact (realBridge h).mul ih px
  refine ⟨_,a,?_,?_⟩
  · convert p₀.pow i using 1
    simp only [pow_mul,mul_pow]
  · cases i with
    | zero =>
      simp only [pow_zero,Derivation.map_one_eq_zero,mul_zero,Nat.cast_zero,zero_mul]
      exact Reduces.zero _
    | succ i =>
      have z : Reduces O ((i+1:ℕ):K) ((i+1:ℕ):ResidueField O) :=
        ⟨((i+1:ℕ):O),map_natCast O.subtype (i+1),map_natCast (residue O) (i+1)⟩
      convert (z.mul (p₀.pow i)).mul p₁ using 1
      rw [Derivation.leibniz_pow]
      simp only [nsmul_eq_mul,smul_eq_mul,Nat.succ_sub_one,
        Nat.mul_succ,pow_add,pow_mul,mul_pow]
      ring

end Fit

end QSR.Integration.Ord.AxisField.Fast
