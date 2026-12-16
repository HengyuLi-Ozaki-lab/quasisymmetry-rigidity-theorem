import RatesW0c
import UnitW0c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {μ : K} {l : ResidueField O}

def Positive0c {F : Type} [Field F] (w : F) : Prop :=
  ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧ (n:F)*w=m

theorem positive0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) (out : x ∉ O)
    (r : Reduces O (μ*δ x/x) l) : Positive0c l := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨n,m,nn,s⟩ := nonnegative0c h l2 f rank co pole c mx out r
  refine ⟨n,m,nn,?_,s⟩
  intro m0
  rw [m0,Nat.cast_zero] at s
  have z := (mul_eq_zero.mp s).resolve_left (Nat.cast_ne_zero.mpr nn)
  rw [z] at r
  exact pole_rate0c h l2 f rank co c mx out r

theorem speed_upper0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) (nx : x ≠ 0)
    (z : Reduces O (x/j h^2) 0) (r : Reduces O (μ*δ x/x) l) :
    Positive0c (2-l) := by
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have np : j h^2/x ∉ O := by
    intro mem
    have p := z.mul (Reduces.self (⟨_,mem⟩ : O))
    change Reduces O (x/j h^2 * (j h^2/x)) (0*_) at p
    rw [div_mul_div_cancel₀ (pow_ne_zero 2 c.nj),div_self nx,zero_mul] at p
    exact zero_ne_one (p.unique (Reduces.one O))
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have eq : μ*δ (j h^2/x)/(j h^2/x) = 2 - μ*δ x/x := by
    rw [deriv_div δ _ _ nx,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    rw [show (2:K) - μ*δ x/x = 2*(μ*δ (j h)/j h) - μ*δ x/x by rw [c.norm,mul_one]]
    field_simp [c.nj]
    ring
  exact positive0c h l2 f rank co pole c (div_mem (pow_mem mj 2) mx) np
    (by rw [eq];exact two.sub r)

def Profile0c (O : ValuationSubring K) : Prop :=
  let μ := j h / δ (j h)
  (∀ x ∈ intrinsic h, Reduces O (μ*δ x/x) 0 ↔ x ∈ O ∧ x⁻¹ ∈ O) ∧
  (U h ∉ O → ∃ l : ResidueField O,
    Reduces O (μ*δ (U h)/U h) l ∧ Positive0c l ∧ Positive0c (2-l) ∧
    Reduces O (δ (U h)/(W h*U h)) (-l) ∧
    Reduces O (δ (δ (U h))/(W h^2*U h)) (l*(l+1)) ∧
    (l=1 ↔ U h/j h ∈ O ∧ j h/U h ∈ O) ∧
    ((l-1)*(4*l+1)=0 → U h/j h ∈ O ∧ j h/U h ∈ O))

theorem profile0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (pr : Principal0b h O co) : Profile0c h O := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold Profile0c
  intro μ
  obtain ⟨c,ra,_,_,z⟩ := pr
  refine ⟨fun _ mx => unit_rate0c h l2 f rank co c mx,fun out => ?_⟩
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mx : U h ∈ intrinsic h := lo (first_coords h).2.2.1
  have nx : U h ≠ 0 := fun e => out (e.symm ▸ O.zero_mem)
  obtain ⟨l,rl⟩ := (show ∃ l, Reduces O (μ*δ (U h)/U h) l from
    ⟨_,Reduces.self (⟨_,c.log _ mx⟩ : O)⟩)
  have w : Reduces O (μ*W h) (-1) := by rw [shear h,mul_left_comm];exact ra
  obtain ⟨one,two⟩ := physical_rate0c h c w mx nx rl
  have pos := positive0c h l2 f rank co pole c mx out rl
  have same := same_rate0c h l2 f rank co c mx nx rl
  refine ⟨l,rl,pos,speed_upper0c h l2 f rank co pole c mx nx z rl,one,two,same,fun q => same.mp ?_⟩
  rcases mul_eq_zero.mp q with e | e
  · exact sub_eq_zero.mp e
  obtain ⟨a,b,na,_,law⟩ := pos
  exfalso
  apply (show ((a+4*b:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  push_cast
  linear_combination (a:ResidueField O)*e - 4*law

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessW0c (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        ∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O → Principal0b h O co ∧ Profile0c h O) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg _ co pole => by
      have pr := principal0b h r rows l2 f rank alg co pole
      exact ⟨pr,profile0c h l2 f rank co pole pr⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
