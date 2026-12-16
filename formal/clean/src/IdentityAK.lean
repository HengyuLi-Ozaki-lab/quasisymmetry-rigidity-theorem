import KineticAK
import RatesAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

variable {T W L j : K} {l j₀ i : ResidueField O}

noncomputable section


theorem identity (g : Tangent69 h O η) (nn : n≠0)
    (d : Data h O η r z x y T W L j n t w l j₀ i) :
    let E := 4*z^2*r+4*z
    let M := eqM2g (x-2) z E (η*δ z)/η
    let Q := eqQ2g (x-2) z E y (η*δ y)/η
    let B := eqB2g (x-2) z E y/η
    let X := ax z T W L j
    let Y := ay z T W L j
    let G := secQ z r (x-2) y X Y η
    let a := x-px z r-η*X
    let b := y-py z r-η*Y
    4*(η*δ a-adot z r a b)=η*rx z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G ∧
    4*(η*δ b)-bdot z r a b=η*ry z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G ∧
    4*(η*δ (r^3)-cdot z r a)=η*rc z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G ∧
    obs z r a b=η*(B-secB z r (x-2) y X Y η) := by
  intro E M Q B X Y G a b
  have hm : eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)=η*M :=
    (mul_div_cancel₀ _ g.ne).symm
  have hq : 4*(η*δ y)+rowQ z x y (4*z^2*r)=η*Q := by
    unfold Q
    rw [mul_div_cancel₀ _ g.ne]
    unfold rowQ eqQ2g E
    ring
  have hb : rowL z x y (4*z^2*r)=η*B := (mul_div_cancel₀ _ g.ne).symm
  obtain ⟨p,q⟩ := drates (X:=X) (d.rz.nonzero nn) hm d.dd
  obtain ⟨tx,ty⟩ := gradients d
  change η*δ X = _ at tx
  change η*δ Y = _ at ty
  obtain ⟨dx,dy,dr⟩ := dev z r η
  have ax : px z r+a=x-η*X := by unfold a;ring
  have ay : py z r+b=y-η*Y := by unfold b;ring
  have h1 := diffQ z r (x-2) y X Y η
  have h2 := diffB z r (x-2) y X Y η
  rw [sub_add_cancel,show x-2-η*X+2=x-η*X by ring] at h1 h2
  have p₁ : η*δ a=y-dpx z r (η*δ z) (η*δ r)-η*(-(x-2)*X+η*δ X) := by
    unfold a
    rw [map_sub,map_sub,mul_sub,mul_sub,d.dx,dx,Derivation.leibniz δ η X,smul_eq_mul,smul_eq_mul,d.de]
    ring
  have p₂ : η*δ b=η*δ y-dpy z r (η*δ z) (η*δ r)-η*(-(x-2)*Y+η*δ Y) := by
    unfold b
    rw [map_sub,map_sub,mul_sub,mul_sub,dy,Derivation.leibniz δ η Y,smul_eq_mul,smul_eq_mul,d.de]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold adot rx
    rw [p₁,ax,ay,tx,p,q]
    unfold dpx
    ring
  · unfold bdot ry
    rw [p₂,ax,ay,ty,p,q]
    unfold dpy G
    linear_combination hq - h1
  · unfold cdot rc
    rw [dr,ax,q]
    ring
  · unfold obs
    rw [ax,ay]
    linear_combination hb - h2
end
end QSR.Integration.Ord.AxisField.Lower.MixedAK
