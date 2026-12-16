import GradeN1
import SupportN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w f g : K} {d i j p q t r s u : ℕ}

theorem GradeN1.prod {F : ℕ → K} {I P Q : ℕ → ℕ}
    (a : ∀ j<n, GradeN1 O x y z η d (I j) (P j) (Q j) (F j)) :
    GradeN1 O x y z η d (∑ i ∈ Finset.range n, I i) (∑ i ∈ Finset.range n, P i)
      (∑ i ∈ Finset.range n, Q i) (∏ i ∈ Finset.range n, F i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Finset.prod_empty]
    exact constN1 _ _ _ _ _ O.one_mem (by simp)
  | succ n ih =>
    simp only [Finset.sum_range_succ,Finset.prod_range_succ]
    exact (ih (fun j l => a j (by omega))).mul (a n (by omega))

def SlotsN1 (O : ValuationSubring K) (x y z η : K) (d : ℕ) (c : K) (σ : ℕ → K) :=
  ∀ i : ℕ, i<36 → GradeN1 O x y z η d (countN1 i) (speedW1k i) (shearN1 i)
    (c^wt68 i*η^speedW1k i*σ i)

variable {c : K} {σ : ℕ → K} {M N A m₀ : ℕ} {v : Raw}

theorem monoN1 (ct : GradeN1 O x y z η d 0 0 0 c)
    (en : GradeN1 O x y z η d 2 4 0 f) (eq : c^4*f=η)
    (slots : SlotsN1 O x y z η d c σ) (ok : goodN1 N M A m₀ = true) :
    GradeN1 O x y z η d 2 A 0 (c^N*η^M*Pack.value σ m₀) := by
  have a := GradeN1.prod (n:=36) (I:=fun j => countN1 j*digit m₀ j)
    (P:=fun j => speedW1k j*digit m₀ j) (Q:=fun j => shearN1 j*digit m₀ j)
    (F:=fun j => (c^wt68 j*η^speedW1k j*σ j)^digit m₀ j)
    (fun j l => (slots j l).pow (digit m₀ j))
  have val : GradeN1 O x y z η d (cost63 countN1 m₀ 36) (cost63 speedW1k m₀ 36)
      (cost63 shearN1 m₀ 36) (c^(cost63 wt68 m₀ 36)*η^(cost63 speedW1k m₀ 36)*Pack.value σ m₀) := by
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at a
    rw [cost_sumx,cost_sumx,cost_sumx,cost_sumx]
    exact a
  simp only [goodN1,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨l,h⟩,u⟩,v⟩ := ok
  let b := cost63 speedW1k m₀ 36
  let i := cost63 wt68 m₀ 36
  let r := M-b
  have pr := ((ct.pow (N+4*r-i)).mul (en.pow r)).mul val
  change GradeN1 _ _ _ _ _ _ _ _ _ (c^(N+4*r-i)*f^r*(c^i*η^b*Pack.value σ m₀)) at pr
  rw [show c^(N+4*r-i)*f^r*(c^i*η^b*Pack.value σ m₀) =
      c^(N+4*r-i)*c^i*f^r*η^b*Pack.value σ m₀ by ring,
    ←pow_add,Nat.sub_add_cancel h,pow_add, pow_mul, mul_assoc (c^N) ((c^4)^r),
    ←mul_pow,eq,mul_assoc (c^N),←pow_add,Nat.sub_add_cancel l] at pr
  simp only [Nat.zero_mul,zero_add] at pr
  exact pr.lower (by dsimp [r,b];omega) (by dsimp [r,b];omega)

theorem rawN1 (ct : GradeN1 O x y z η d 0 0 0 c)
    (en : GradeN1 O x y z η d 2 4 0 f) (eq : c^4*f=η)
    (slots : SlotsN1 O x y z η d c σ) (ok : allN1 N M A v = true) :
    GradeN1 O x y z η d 2 A 0 (c^N*η^M*v.meaning σ) := by
  induction v with
  | nil =>
    change GradeN1 _ _ _ _ _ _ _ _ _ (_ * 0)
    rw [mul_zero]
    intro j
    rw [Function.iterate_fixed (show timeW1m η 0=0 by rw [timeW1m,map_zero,mul_zero])]
    exact OrderW1m.zero ..
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have w : (u:K)∈O := by rw [← map_intCast O.subtype u];exact SetLike.coe_mem (u:O)
    have out := ((monoN1 ct en eq slots v).scale w (Derivation.map_intCast δ u)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:K),mul_comm (u:K)]
    exact out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem liftN1 (h : Ready u m) (r : Remaining) (co : ConstantsIn O)
    (ct : GradeN1 O x y z η d 0 0 0 (k h)⁻¹)
    (en : GradeN1 O x y z η d 2 4 0 f) (eq : (k h)⁻¹^4*f=η)
    (slots : SlotsN1 O x y z η d (k h)⁻¹ (symbol55 h r))
    (N M A : ℕ) (t : Term55) (cert : checkN1 N M A (Pack.runCode t) = true) :
    GradeN1 O x y z η d 2 A 0 ((k h)⁻¹ ^ N * η^M * read55 h r t) := by
  let v := Pack.runCode t
  obtain ⟨ok,w⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,e⟩ := runCode_spec h r t ok
  have num := rawN1 ct en eq slots w
  rw [e] at num
  let a := realInclusion m.a
  have nz : (v.s:K) * a^v.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ ((map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have id : ((v.s:K)*a^v.d)⁻¹=algebraMap ℂ K (((v.s:ℂ)*(m.a:ℂ)^v.d)⁻¹) := by
    rw [map_inv₀,map_mul,map_natCast,map_pow];rfl
  have out := num.scale (show ((v.s:K)*a^v.d)⁻¹∈O by rw [id];exact co _)
    (by rw [id];exact Derivation.map_algebraMap δ _)
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change GradeN1 _ _ _ _ _ _ _ _ _ (((k h)⁻¹^(N+v.d)*η^M*(read55 h r t*(v.s:K)*
    (k h*a)^v.d))*((v.s:K)*a^v.d)⁻¹) at out
  rw [pow_add,mul_pow,show (k h)⁻¹^N * (k h)⁻¹^v.d * η^M *
      (read55 h r t * (v.s:K) * (k h ^ v.d * a^v.d)) =
      ((k h)⁻¹^N * η^M * read55 h r t) * ((v.s:K)*a^v.d) *
        ((k h)⁻¹^v.d * (k h)^v.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_inv_cancel_right₀ nz] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
