import RowPW0g
import RowHW0g
import CoordsW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (r : Remaining) {k₀ s : ℂ}

noncomputable def profileN0g (a b lam k₀ : ℂ) : ℂ :=
  -a*b*lam*k₀^2 + 4*a*k₀^2*((r.p₂ 0:ℂ)+1)-2*b*k₀^2*(r.p₂ 2:ℂ)

noncomputable def num0g (a b lam k₀ s : ℂ) : ℂ :=
  profileN0g r a b lam k₀ - 2*a*lam^2 + 12*k₀^2*s*(r.p₂ 1:ℂ)

noncomputable def gamma0g (a b lam k₀ s : ℂ) : ℂ :=
  s*num0g r a b lam k₀ s/(16*a)

noncomputable def profileG0g (a b lam k₀ s : ℂ) : ℂ :=
  8*profileN0g r a b lam k₀ + 5*a*k₀^2-21*a*lam^2 + 126*k₀^2*s*(r.p₂ 1:ℂ)

theorem centerRelations0g (a b l : ℂ) (nk : k₀ ≠ 0) :
    2*k₀^4*center0g a l k₀ - (a*l*k₀^2-2*a^2) = 0 ∧
      k₀^4*drift0g a b l k₀ - (a*b*k₀^4-a^2) = 0 := by
  unfold drift0g shearC0g center0g
  constructor <;> field_simp [nk] <;> ring

theorem compressP0g (nk : k₀ ≠ 0) (rel : (m.a:ℂ)^2+k₀^4*s^2=0) :
    let a := (m.a:ℂ)
    let b := (m.b:ℂ)
    let l := (m.lam:ℂ)
    secondP0g (m:=m) r k₀ s (center0g a l k₀) (drift0g a b l k₀) 0 =
      16*k₀^12*s*gamma0g r a b l k₀ s := by
  intro a b l
  have na : a ≠ 0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have v : secondP0g (m:=m) r k₀ s (center0g a l k₀) (drift0g a b l k₀) 0 +
      a*k₀^8*num0g r a b l k₀ s =
      4*k₀^4*(-2*a^2+7*a*b*k₀^4-2*a*k₀^2*l+32*k₀^4*s^2)*(a^2+k₀^4*s^2) := by
    obtain ⟨u,v⟩ := centerRelations0g a b l nk
    unfold secondP0g num0g profileN0g
    linear_combination (norm := ring1!)
      (-2*k₀^4*(2*center0g a l k₀*k₀^4-6*a^2-a*k₀^2*l+14*k₀^4*s^2))*u +
      24*k₀^8*s^2*v
  change a^2+k₀^4*s^2=0 at rel
  rw [rel,mul_zero] at v
  rw [eq_neg_of_add_eq_zero_left v]
  unfold gamma0g
  field_simp [na]
  linear_combination -16*k₀^8 * num0g r a b l k₀ s * rel

theorem compressH0g (nk : k₀ ≠ 0) (rel : (m.a:ℂ)^2+k₀^4*s^2=0) :
    let a := (m.a:ℂ)
    let b := (m.b:ℂ)
    let l := (m.lam:ℂ)
    secondH0g (m:=m) r k₀ s (center0g a l k₀) (drift0g a b l k₀) 0 +
      24*a^2*k₀^12*gamma0g r a b l k₀ s*76 =
      12*a*k₀^12*s*profileG0g r a b l k₀ s := by
  intro a b l
  have na : a ≠ 0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have ga : a*gamma0g r a b l k₀ s=s*num0g r a b l k₀ s/16 := by
    unfold gamma0g
    field_simp [na]; ring
  obtain ⟨u,v⟩ := centerRelations0g a b l nk
  unfold secondH0g profileG0g profileN0g
  unfold num0g profileN0g at ga
  linear_combination (norm := ring1!)
    (-6*k₀^8*s*(88*center0g a l k₀*k₀^4-526*a^2-10*a*b*k₀^4-5*a*k₀^2*l+
      184*k₀^4*s^2+6*k₀^2*(r.p₂ 2:ℂ)))*u -
    24*k₀^8*s*(50*a^2+k₀^4*s^2)*v +
    (4*k₀^8*(1214*a^2*s-70*a*b*k₀^4*s-159*a*k₀^2*l*s-54*a*k₀^2*(r.p₂ 1:ℂ)+
      384*k₀^4*s^3+42*k₀^2*s*(r.p₂ 2:ℂ)))*rel +
    1824*a*k₀^12*ga

theorem indices0g {F : Type} [Field F] [CharZero F] {l : F} (p : l*(2*l-5)=0)
    (h : 2*l^3-31*l^2+74*l+36=0) : False := by
  rcases mul_eq_zero.mp p with z|z
  · rw [z] at h
    norm_num at h
  have n : (117:F) = 0 := by linear_combination 2*h - (2*l^2-26*l+9)*z
  norm_num at n

end QSR.Integration.Ord.AxisField.Lower
