import FinalAC
import Share0v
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
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


variable {s z w c x y : F} {a u C : ResidueField V}

structure RankOne (D : Derivation ℂ F F) (w : F) : Prop where
  tr : Transcendental ℂ w
  alg : ∀ P : IntermediateField ℂ F, w∈P → ∀ x : F, IsAlgebraic P x

structure LogPlace (V : ValuationSubring F) (D : Derivation ℂ F F) (s : F) : Prop where
  co : ConstantsIn V
  ns : s≠0
  mem : s∈V
  log : ∀ z : F, s*D z/z∈V
  still : ∀ z∈V, Reduces V (s*D z) 0
  strict : ∀ z : F, z≠0 → Reduces V z 0 →
    ∀ r, Reduces V (s*D z/z) r → PosIW1i r

structure Center (V : ValuationSubring F) (D : Derivation ℂ F F) (s z w c : F)
    (a u C : ResidueField V) : Prop extends LogPlace V D s where
  nz : z≠0
  small : Reduces V z 0
  rate : Reduces V (D s) a
  shear : Reduces V (s*w) u
  param : Reduces V (s^2*c) C
  cases : (a=1 ∧ u=0 ∧ C=0 ∧ w∈V) ∨
    (a=0 ∧ 2*u+1=0 ∧ C+u^2=0 ∧ w∈V) ∨
    (a=1 ∧ u=1 ∧ C=0)

def Rows (D : Derivation ℂ F F) (z w c x y : F) : Prop :=
  D z=2*z*(x-y) ∧
  ∃ P Q T : F,
    z*(D x+3*w*x+P)+c-2*w^2+2*w*x+(10*w-8*x)*y+4*D y+8*y^2=0 ∧
    z*(2*D x-D y+2*c+6*w^2-12*w*x+8*x^2-w*y+2*x*y-y^2)+
      (-4*c-6*w^2-4*w*x+(6*w+16*x)*y-8*D y-16*y^2)=0 ∧
    8*D x+2*c-64*y^2+30*w*y+48*x*y-23*w^2+44*w*x-32*x^2+z*Q+z^2*w^3*T=0 ∧
    ∀ (V : ValuationSubring F) (_ : ConstantsIn V) (_ : z∈V),
    T∈V ∧
    (∀ b : F, b∈V → b*w∈V → b^2*P∈V) ∧
    ∀ b : F, b∈V → b*w∈V → b*x∈V → b*y∈V →
      b^2*D x∈V → b^2*D y∈V → b^2*Q∈V

theorem datum (z : F) (mz : z∈V) : ∃ r, Reduces V z r := ⟨_,Reduces.self (⟨_,mz⟩:V)⟩

theorem numV (V : ValuationSubring F) (n : ℕ) : Reduces V (n:F) n :=
  ⟨(n:V),map_natCast V.subtype _,map_natCast _ _⟩

theorem smallMul {x y : F} (p : Reduces V x 0) (b : y∈V) : Reduces V (x*y) 0 := by
  simpa only [zero_mul] using p.mul (Reduces.self (⟨_,b⟩:V))

theorem sumLog (g : LogPlace V D s) {x y : F} {r v : ResidueField V}
    (nx : x≠0) (ny : y≠0)
    (px : Reduces V (s*D x/x) r) (py : Reduces V (s*D y/y) v) :
    Reduces V (s*D (x*y)/(x*y)) (r+v) := by
  convert px.add py using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  <;> ring

theorem LogPlace.stationary (g : LogPlace V D s)
    {x : F} {r v : ResidueField V} (p : Reduces V x r) (nr : r≠0)
    (l : Reduces V (s*D x/x) v) : v=0 := by
  have h := (g.still _ (as_member p)).div p nr
  rw [zero_div] at h
  exact l.unique h

theorem LogPlace.weight (g : LogPlace V D s)
    {x b : F} {r v : ResidueField V} (p : Reduces V (b*x) r)
    (d : Reduces V (b/s) v) (l : Reduces V (s*D x/x) u) :
    Reduces V (b^2*D x) (v*r*u) := by
  by_cases nx : x=0
  · rw [nx,mul_zero] at p
    rw [nx,map_zero,mul_zero,p.unique (Reduces.zero V),mul_zero,zero_mul]
    exact Reduces.zero V
  have ns := g.ns
  convert (d.mul p).mul l using 1
  field_simp
  <;> ring

theorem LogPlace.scaled (g : LogPlace V D s)
    {x : F} {r : ResidueField V} (p : Reduces V (s*x) r)
    (d : Reduces V (D s) a) : Reduces V (s^2*D x) (-a*r) := by
  have h := g.still _ (as_member p)
  have b := h.sub (d.mul p)
  rw [zero_sub,←neg_mul] at b
  convert b using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem LogPlace.shrink [CharZero (ResidueField V)] (g : LogPlace V D s)
    {x : F} {r : ResidueField V} (l : Reduces V (s*D x/x) r)
    (p : PosIW1i r) : Reduces V x 0 := by
  by_cases ix : x∈V
  · obtain ⟨a,u⟩ := datum _ ix
    by_cases na : a=0
    · rwa [na] at u
    exact (nonzeroIW1i p (g.stationary u na l)).elim
  have nx : x≠0 := by intro e;rw [e] at ix;exact ix V.zero_mem
  obtain ⟨b,eq,_,sm⟩ := pole_inverse ix
  have tiny : Reduces V x⁻¹ 0 := ⟨b,eq_inv_of_mul_eq_one_left eq,sm⟩
  have q : Reduces V (s*D x⁻¹/x⁻¹) (-r) := by
    convert l.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    <;> ring
  obtain ⟨u,hu,eu⟩ := p
  obtain ⟨v,hv,ev⟩ := g.strict _ (inv_ne_zero nx) tiny _ q
  have nz : ((u+v:ℚ):ResidueField V)≠0 := Rat.cast_ne_zero.mpr (add_pos hu hv).ne'
  apply (nz ?_).elim
  rw [Rat.cast_add,←eu,←ev,add_neg_cancel]

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
