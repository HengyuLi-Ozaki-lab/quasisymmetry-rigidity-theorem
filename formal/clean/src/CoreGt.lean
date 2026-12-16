import FinalGn
import LemmaW0h

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGt
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f


theorem drop {x j : K} (tx : Transcendental ℂ x)
    (fin : ∀ O : ValuationSubring K, ConstantsIn O → x ∈ O → j ∈ O)
    (p q a b c d f g : ℝ)
    (eq : (x^3+realInclusion p*x+realInclusion q)^2*j=realInclusion a + x*(realInclusion b+x*(realInclusion c+x*(realInclusion d+x*(realInclusion f+x*realInclusion g))))) : j=0 := by
  have pole (O : ValuationSubring K) (co : ConstantsIn O) (out : x∉O) : Reduces O j 0 := by
    have hn : x≠0 := fun h => out (h ▸ O.zero_mem)
    obtain ⟨s,one,_,small⟩ := pole_inverse out
    have w : Reduces O x⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
    have r (t : ℝ) : Reduces O (realInclusion t) _ := co.specialize (t:ℂ)
    have z : Reduces O (x⁻¹^3*(x^3+realInclusion p*x+realInclusion q)) 1 := by
      rw [show x⁻¹^3*(x^3+realInclusion p*x+realInclusion q)=1+realInclusion p*x⁻¹^2+realInclusion q*x⁻¹^3 by field_simp;ring]
      simpa only [zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),mul_zero,add_zero]
        using ((Reduces.one O).add ((r p).mul (w.pow 2))).add ((r q).mul (w.pow 3))
    have e : Reduces O ((x⁻¹^3*(x^3+realInclusion p*x+realInclusion q))^2*j) 0 := by
      rw [mul_pow,mul_assoc,eq]
      rw [show (x⁻¹^3)^2*(realInclusion a + x*(realInclusion b+x*(realInclusion c+x*(realInclusion d+x*(realInclusion f+x*realInclusion g))))) =
          x⁻¹*(realInclusion g+x⁻¹*(realInclusion f+x⁻¹*(realInclusion d+x⁻¹*(realInclusion c+x⁻¹*(realInclusion b+x⁻¹*realInclusion a)))))
          by linear_combination (realInclusion b * x⁻¹^5 * (1) + realInclusion c * x⁻¹^4 * (1+(x*x⁻¹)^1) + realInclusion d * x⁻¹^3 * (1+(x*x⁻¹)^1+(x*x⁻¹)^2) + realInclusion f * x⁻¹^2 * (1+(x*x⁻¹)^1+(x*x⁻¹)^2+(x*x⁻¹)^3) + realInclusion g * x⁻¹^1 * (1+(x*x⁻¹)^1+(x*x⁻¹)^2+(x*x⁻¹)^3+(x*x⁻¹)^4)) * mul_inv_cancel₀ hn]
      exact smulW1f w (as_member ((r g).add (w.mul ((r f).add (w.mul ((r d).add
        (w.mul ((r c).add (w.mul ((r b).add (w.mul (r a))))))))))))
    have i := e.div (z.pow 2) (pow_ne_zero 2 one_ne_zero)
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 (z.nonzero one_ne_zero)),zero_div] at i
  have alg : IsAlgebraic ℂ j := by
    apply Classical.byContradiction
    intro tj
    obtain ⟨O,co,out⟩ := place_over_field ℂ tj
    by_cases mem : x∈O
    · exact out (fin O co mem)
    exact out (as_member (pole O co mem))
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq0 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {j})
  have mj := IntermediateField.mem_adjoin_simple_self ℂ j
  rw [eq0] at mj
  obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp mj
  obtain ⟨O,co,out⟩ := place_over_field ℂ tx
  have e := pole O co out
  rw [←hu] at e ⊢
  have u0 : u=0 := (map_eq_zero (putConstant co)).mp (((show ConstantsIn O from co).specialize u).unique e)
  rw [u0,map_zero]

open Polynomial
theorem coefficients (x : K) (tr : Transcendental ℂ x) (a b c d e f : ℝ)
    (eq : realInclusion a+x*(realInclusion b+x*(realInclusion c+x*(realInclusion d+x*(realInclusion e+x*realInclusion f))))=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  let C' := fun y : ℝ => Polynomial.C (y:ℂ)
  have h : C' a+Polynomial.X*(C' b+Polynomial.X*(C' c+Polynomial.X*(C' d+
      Polynomial.X*(C' e+Polynomial.X*C' f))))=0 := by
    apply transcendental_iff.mp tr
    simp only [C',map_add,map_mul,aeval_C,aeval_X]
    exact eq
  obtain ⟨za,h⟩ := peel0h _ _ h
  obtain ⟨zb,h⟩ := peel0h _ _ h
  obtain ⟨zc,h⟩ := peel0h _ _ h
  obtain ⟨zd,h⟩ := peel0h _ _ h
  obtain ⟨ze,h⟩ := peel0h _ _ h
  exact ⟨za,zb,zc,zd,ze,Complex.ofReal_eq_zero.mp (Polynomial.C_eq_zero.mp h)⟩

end QSR.Integration.Ord.AxisField.Lower.HarmonicGt


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGt
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f



section Scalar
variable {E : Type} [_root_.Field E] [CharZero E]
noncomputable def F (p q r x : E) := x^4+p*x^2+q*x+r
noncomputable def D (p q x : E) := x^3+p/2*x+q/4
noncomputable def G (m n x : E) := x^2+m*x+n
noncomputable def S (m n x : E) := (x+m)^2+2*n
noncomputable def a0 (p q r m n : E) : E := -m^2*q^2/16 + n^2*r - n*q^2/8
noncomputable def a1 (p q r m n : E) : E := -m^2*p*q/4 + 2*m*n*r - m*q^2/8 + n^2*q - n*p*q/2
noncomputable def a2 (p q r m n : E) : E := -m^2*p^2/4 + m^2*r + 2*m*n*q - m*p*q/2 + n^2*p - n*p^2/2 + 2*n*r - q^2/16
noncomputable def a3 (p q r m n : E) : E := m^2*q/2 + 2*m*n*p - m*p^2/2 + 2*m*r + n*q - p*q/4
noncomputable def a4 (p q r m n : E) : E := m*q + n^2 - p^2/4 + r
noncomputable def a5 (p q r m n : E) : E := 2*m*n + q/2

theorem division (p q r m n x : E) :
    F p q r x * G m n x ^ 2 - D p q x ^ 2 * S m n x =
      a0 p q r m n+x*(a1 p q r m n+x*(a2 p q r m n+x*(a3 p q r m n+x*(a4 p q r m n+x*(a5 p q r m n))))) := by
  unfold F G D S a0 a1 a2 a3 a4 a5
  ring

theorem shape (p q r m n : E)
    (eq₂ : a2 p q r m n=0) (eq₃ : a3 p q r m n=0)
    (eq₄ : a4 p q r m n=0) (eq₅ : a5 p q r m n=0) (nn : n ≠ 0) :
    q= -4*m*n ∧ r=4*m^2*n-n^2+p^2/4 ∧ p=2*n-2*m^2 := by
  unfold a5 at eq₅
  have z : q= -4*m*n := by linear_combination 2*eq₅
  subst q
  unfold a4 at eq₄
  have h : r=4*m^2*n-n^2+p^2/4 := by linear_combination eq₄
  subst r
  unfold a2 at eq₂
  unfold a3 at eq₃
  refine ⟨rfl,rfl,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nn)
  linear_combination eq₂-2*m*eq₃/3
end Scalar

theorem shift (x : K) (tr : Transcendental ℂ x) (p q r m n : ℝ)
    (eq : F (realInclusion p) (realInclusion q) (realInclusion r) x*G (realInclusion m) (realInclusion n) x^2-D (realInclusion p) (realInclusion q) x^2*S (realInclusion m) (realInclusion n) x=0)
    (nn : n≠0) :
    q= -4*m*n ∧ r=4*m^2*n-n^2+p^2/4 ∧ p=2*n-2*m^2 := by
  rw [division] at eq
  have qz := coefficients x tr (a0 p q r m n) (a1 p q r m n) (a2 p q r m n) (a3 p q r m n) (a4 p q r m n) (a5 p q r m n) (by
    simp only [a0,a1,a2,a3,a4,a5,map_add,map_neg,map_mul,map_div₀,map_sub,map_ofNat,map_pow] at eq ⊢
    exact eq)
  exact shape p q r m n qz.2.2.1 qz.2.2.2.1 qz.2.2.2.2.1 qz.2.2.2.2.2 nn

theorem bound (x j : K) (tr : Transcendental ℂ x) (p q r m n c : ℝ)
    (fin : ∀ O : ValuationSubring K, ConstantsIn O → x∈O → j∈O)
    (eq : D (realInclusion p) (realInclusion q) x^2*j = realInclusion c*(F (realInclusion p) (realInclusion q) (realInclusion r) x*G (realInclusion m) (realInclusion n) x^2-
      D (realInclusion p) (realInclusion q) x^2*S (realInclusion m) (realInclusion n) x)) : j=0 := by
  apply drop tr fin (p/2) (q/4) (c*a0 p q r m n) (c*a1 p q r m n) (c*a2 p q r m n) (c*a3 p q r m n) (c*a4 p q r m n) (c*a5 p q r m n)
  rw [division] at eq
  simp only [D,a0,a1,a2,a3,a4,a5,map_add,map_neg,map_mul,map_div₀,map_sub,map_ofNat,map_pow] at eq ⊢
  linear_combination eq

end QSR.Integration.Ord.AxisField.Lower.HarmonicGt


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGt
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f



structure Center (z y : K) (N c p q r m n : ℝ) : Prop where
  tr : Transcendental ℂ z
  nc : 0<c
  nn : N≠0
  real : conjugateK z=z
  fin : ∀ O : ValuationSubring K, ConstantsIn O → z∈O → δ z∈O
  law : y^2= -realInclusion c * F (realInclusion p) (realInclusion q) (realInclusion r) z
  drive : δ y= -2*realInclusion c*realInclusion N*G (realInclusion m) (realInclusion n) z

theorem constRate (d : ℝ) : δ (realInclusion d)=0 :=
  Derivation.map_algebraMap δ (d:ℂ)

theorem not_real {z : K} (tr : Transcendental ℂ z) (d : ℝ) : z≠realInclusion d := by
  intro eq
  rw [eq] at tr
  exact tr (isAlgebraic_algebraMap (A:=K) (d:ℂ))

namespace Center
variable {z y : K} {N c p q r m n : ℝ} (a : Center z y N c p q r m n)
include a

theorem flux : D (realInclusion p) (realInclusion q) z * δ z = realInclusion N * y * G (realInclusion m) (realInclusion n) z := by
  have u := congrArg δ a.law
  simp only [F,pow_succ,pow_zero,map_add,map_neg,Derivation.leibniz,Derivation.map_one_eq_zero,
      smul_eq_mul,constRate,a.drive] at u
  apply mul_left_cancel₀ (show 4*realInclusion c≠0 from mul_ne_zero (by norm_num)
    ((map_ne_zero realInclusion).mpr a.nc.ne'))
  unfold D
  linear_combination u

theorem long : (δ z)^2 + realInclusion c * (realInclusion N)^2 * S (realInclusion m) (realInclusion n) z=0 := by
  apply bound z _ a.tr p q r m n (-c*N^2)
  · intro O co iz
    have mem : S (realInclusion m) (realInclusion n) z∈O := by
      unfold S
      exact O.toSubring.add_mem (O.pow_mem (O.toSubring.add_mem iz (co (m:ℂ))) 2)
        (O.toSubring.mul_mem (show (2:K)∈O from by simpa only [one_add_one_eq_two] using O.toSubring.add_mem O.one_mem O.one_mem)
          (co (n:ℂ)))
    exact O.toSubring.add_mem (O.pow_mem (a.fin O co iz) 2) (O.toSubring.mul_mem
        (O.toSubring.mul_mem (co (c:ℂ)) (O.pow_mem (co (N:ℂ)) 2)) mem)
  have v := congrArg (fun x : K => x^2) a.flux
  dsimp only at v
  rw [mul_pow,mul_pow,mul_pow,a.law] at v
  rw [map_mul,map_neg,map_pow,mul_add,v]
  ring

theorem pure :
    F (realInclusion p) (realInclusion q) (realInclusion r) z * G (realInclusion m) (realInclusion n) z^2 -
      D (realInclusion p) (realInclusion q) z^2 * S (realInclusion m) (realInclusion n) z=0 := by
  have v := congrArg (fun x : K => x^2) a.flux
  dsimp only at v
  rw [mul_pow,mul_pow,mul_pow,a.law] at v
  apply mul_left_cancel₀ (show realInclusion c * (realInclusion N)^2≠0 from mul_ne_zero ((map_ne_zero realInclusion).mpr a.nc.ne')
    (pow_ne_zero 2 ((map_ne_zero realInclusion).mpr a.nn)))
  linear_combination v - (D (realInclusion p) (realInclusion q) z)^2 * a.long

theorem negative : n<0 := by
  let w := δ z / (realInclusion N * realInclusion (Real.sqrt c))
  have ne : realInclusion N≠0 := (map_ne_zero realInclusion).mpr a.nn
  have nr : realInclusion (Real.sqrt c)≠0 := (map_ne_zero realInclusion).mpr (Real.sqrt_pos.mpr a.nc).ne'
  have rw0 : conjugateK w=w := by
    unfold w
    rw [map_div₀,map_mul,conjugateK_delta,a.real,conjR0h,conjR0h]
  have rz : conjugateK (z+realInclusion m)=z+realInclusion m := by rw [map_add,a.real,conjR0h]
  have nz : z+realInclusion m ≠0 := fun e => not_real a.tr (-m) ((eq_neg_of_add_eq_zero_left e).trans
    (map_neg realInclusion m).symm)
  have eq : w^2+(z+realInclusion m)^2+realInclusion (2*n)=0 := by
    have t := a.long
    unfold S at t
    unfold w
    rw [map_mul,map_ofNat,div_pow,mul_pow,←map_pow realInclusion (Real.sqrt c),Real.sq_sqrt a.nc.le]
    have nc : realInclusion c ≠0 := (map_ne_zero realInclusion).mpr a.nc.ne'
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ne) nc)
    rw [mul_add,mul_add,mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 ne) nc)]
    linear_combination t
  have nh : 2*n ≤ 0 := realPair0h rw0 rz (2*n) eq
  rcases nh.eq_or_lt with ee|lt
  · rw [ee,map_zero,add_zero] at eq
    have zz : (w/(z+realInclusion m))^2 + (0:K)^2 + realInclusion 1 = 0 := by
      rw [map_one,div_pow]
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      rw [mul_add,mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 nz)]
      linear_combination eq
    exact ((show ¬(1:ℝ)≤0 by norm_num)
       (realPair0h (by rw [map_div₀,rw0,rz]) (map_zero _) 1 zz)).elim
  linarith

theorem pointwise : (z-realInclusion m) * δ z = realInclusion N * y := by
  obtain ⟨eq,_,ep⟩ := shift z a.tr p q r m n a.pure a.negative.ne
  have ng : G (realInclusion m) (realInclusion n) z ≠ 0 := by
    intro ex
    have cc := coefficients z a.tr n m 1 0 0 0 (by
      simp only [map_one,map_zero]
      unfold G at ex
      linear_combination ex)
    exact one_ne_zero cc.2.2.1
  have eqD : D (realInclusion p) (realInclusion q) z=(z-realInclusion m)*G (realInclusion m) (realInclusion n) z := by
    simp only [D,G,eq,ep,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    ring
  have t := a.flux
  rw [eqD] at t
  apply mul_right_cancel₀ ng
  linear_combination t

end Center

end QSR.Integration.Ord.AxisField.Lower.HarmonicGt
