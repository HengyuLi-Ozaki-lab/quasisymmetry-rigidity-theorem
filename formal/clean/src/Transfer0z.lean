import Cert0z
import Split0z

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Static0z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y


open Label0z

theorem realpack {E : Type} [Field E] [CharZero E] (φ : ℝ →+* E)
    (m : Mark Ω B Ψ) (r : Remaining) :
    even (φ m.a) (φ m.b) (φ (r.m₂ 0)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 2)) =
      φ (m.a*Label0z.F m r) ∧
    odd (φ m.a) (φ m.b) (φ (r.m₂ 1)) (φ (r.f₃ 1)) (φ (r.f₃ 3)) =
      φ (m.a*Label0z.D m r) ∧
    multi (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (r.m₂ 0)) (φ (r.m₂ 2)) =
      φ (m.a*Label0z.M m r) := by
  have na := (map_ne_zero φ).mpr m.a_ne
  unfold even odd multi Label0z.F Label0z.D Label0z.M
  simp only [map_add,map_mul,map_sub,map_div₀,map_ofNat]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def Static (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  r.p₂ 1=0 ∧ Label0z.D m r=0 ∧
   ((diff m r=1 ∧ 6*Label0z.F m r=7-3*m.b*r.K₀ ∧ Label0z.M m r=5-3*tag m r/2-m.b*m.lam) ∨
    (diff m r=2 ∧ 6*Label0z.F m r=26-3*m.b*r.K₀ ∧ Label0z.M m r=16-3*tag m r))

theorem convert_labels {E : Type} [Field E] [CharZero E] (φ : ℝ →+* E)
    {w x v : E} (nw : w≠0) (sq : w^2= -(φ m.a*φ m.b))
    (eq : r.p₂ 1=0) (ed : (2*x=w ∧ diff m r=1) ∨ (x=w ∧ diff m r=2))
    (hh : rawH (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2))
      (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2))
      (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) w x 0 v 0 0=0)
    (jj : rawJ (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2))
      (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2))
      (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) w x=0) :
    Static m r := by
  rw [eq,map_zero] at hh jj
  obtain ⟨ev,od,mu⟩ := realpack φ m r
  have rel : m.b*r.p₂ 2=m.a*(r.p₂ 0-diff m r) := by
    unfold diff
    have na := m.a_ne
    field_simp
  rcases ed with ⟨hx,hd⟩|⟨hx,hd⟩
  · rw [hd] at rel
    have z := congrArg φ rel
    rw [map_mul,map_mul,map_sub,map_one] at z
    obtain ⟨hc,jc⟩ := project1 nw sq z hx hh jj
    rw [ev,mu,od] at hc
    rw [ev,od] at jc
    obtain ⟨hd0,hf,hm⟩ := type1 φ sq hd hc jc
    exact ⟨eq,hd0,Or.inl ⟨hd,hf,hm⟩⟩
  · rw [hd] at rel
    have z := congrArg φ rel
    rw [map_mul,map_mul,map_sub,map_ofNat] at z
    obtain ⟨hc,jc⟩ := project2 nw sq z hx hh jj
    rw [ev,mu,od] at hc
    rw [ev,od] at jc
    obtain ⟨hd0,hf,hm⟩ := type2 φ sq hd hc jc
    exact ⟨eq,hd0,Or.inr ⟨hd,hf,hm⟩⟩

end QSR.Integration.Ord.AxisField.Lower.Static0z
