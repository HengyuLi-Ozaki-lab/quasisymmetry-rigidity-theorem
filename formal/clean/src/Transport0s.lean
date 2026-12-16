import Rational0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

section
variable {F L : Type} [Field F] [Field L] {O : ValuationSubring F} {x : F}

theorem small_iff (nx : x ≠ 0) : Reduces O x 0 ↔ x⁻¹ ∉ O := by
  constructor
  · intro red hi
    have q := red.mul (Reduces.self (O:=O) ⟨_,hi⟩)
    change Reduces O (x*x⁻¹) _ at q
    rw [mul_inv_cancel₀ nx,zero_mul] at q
    exact one_ne_zero ((Reduces.one O).unique q)
  · intro out
    obtain ⟨a,e,_,z⟩ := pole_inverse out
    exact ⟨a,by simpa using eq_inv_of_mul_eq_one_left e,z⟩

theorem extend_val (O : ValuationSubring F) (f : F →+* L) :
    ∃ P : ValuationSubring L, ∀ x : F, x∈O ↔ f x∈P := by
  let j : O →+* L := f.comp O.toSubring.subtype
  obtain ⟨P,sub,loc⟩ := IsLocalRing.exists_factor_valuationRing j
  refine ⟨P,fun x => ⟨fun m => sub ⟨x,m⟩,?_⟩⟩
  intro inside
  by_contra out
  obtain ⟨e,p,_,z⟩ := pole_inverse out
  have bad : IsUnit (j.codRestrict P.toSubring sub e) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x,inside⟩,?_⟩
    apply Subtype.ext
    change f (e:F) * f x = 1
    rw [← map_mul,p,map_one]
  exact ((residue_ne_zero_iff_isUnit e).mpr (IsLocalHom.map_nonunit e bad)) z

theorem small_map (P : ValuationSubring L) (f : F →+* L)
    (h : ∀ z : F, z∈O ↔ f z ∈ P) :
    Reduces O x 0 ↔ Reduces P (f x) 0 := by
  by_cases nz : x=0
  · rw [nz,map_zero]
    exact iff_of_true (Reduces.zero _) (Reduces.zero _)
  rw [small_iff nz,small_iff ((map_ne_zero _).mpr nz),h,map_inv₀]

theorem sum_small {ι : Type} {f : ι → F} (s : Finset ι)
    (g : ∀ i, Reduces O (f i) 0) : Reduces O (∑ i∈s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Reduces.zero _
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni]
    simpa only [zero_add] using (g i).add ih
end

class Fits (A M : IntermediateField ℂ K) [Algebra A M] : Prop where
  agree (a : A) : ((algebraMap A M a:M):K) = (a:K)
variable {A M : IntermediateField ℂ K} [Algebra A M] [Fits A M]
variable [FiniteDimensional A M] [Algebra.IsSeparable A M]
variable {O : ValuationSubring K}

omit [FiniteDimensional A M] [Algebra.IsSeparable A M] in
theorem same_base {P : ValuationSubring K}
    (cmp : ∀ a:A, (a:K) ∈ O ↔ (a:K) ∈ P) (a : A) :
    Reduces O (a:K) 0 ↔ Reduces P (a:K) 0 := by
  by_cases n : (a:K)=0
  · rw [n]
    exact iff_of_true (Reduces.zero _) (Reduces.zero _)
  rw [small_iff n,small_iff n]
  exact not_congr (cmp a⁻¹)

theorem trace_into (E : Type) [Field E] [IsAlgClosed E] [Algebra K E] [Algebra A E]
    (matchE : ∀ a:A, algebraMap A E a = algebraMap K E (a:K)) (O : ValuationSubring K) (x : M)
    (sm : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) → Reduces P (x:K) 0) :
    Reduces O ((Algebra.trace A M x : A) : K) 0 := by
  obtain ⟨T,agree⟩ := extend_val O (algebraMap K E)
  apply (small_map T (algebraMap K E) agree).mpr
  rw [←matchE]
  rw [trace_eq_sum_embeddings E]
  apply sum_small
  intro f
  let U := T.comap f.toRingHom
  obtain ⟨P,hP⟩ := extend_val U (algebraMap M K)
  have pc (z : M) : (z:K)∈P ↔ f z∈T := (hP z).symm
  have cmp (a : A) : (a:K)∈O ↔ (a:K)∈P := by
    have ev : ((algebraMap A M a:M):K) = (a:K) := Fits.agree a
    have e := pc (algebraMap A M a)
    rw [ev,AlgHom.commutes] at e
    rw [matchE] at e
    exact (agree _).trans e.symm
  have g := (small_map P (algebraMap M K) hP).mpr (sm P cmp)
  exact (small_map T f.toRingHom (O:=U) (fun _ => Iff.rfl)).mp g

theorem trace_small (O : ValuationSubring K) (x : M)
    (sm : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) → Reduces P (x:K) 0) :
    Reduces O ((Algebra.trace A M x : A) : K) 0 :=
  trace_into (A:=A) (AlgebraicClosure K) (fun _ => rfl) O x sm

end QSR.Integration.Ord.AxisField.Lower.Time0s
