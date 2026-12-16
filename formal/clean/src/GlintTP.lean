import GlintCoreTP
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
namespace CommonTP
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

open CommonTM

theorem three {E x y a b c : K} {z : ℂ}
    (se : Reduces O E 0) (ne : E≠0) (co : ConstantsIn O)
    (vx : x∈O) (vy : y∈O)
    (ha : a=turn z) (hb : b=0) (hc : c=a+E*b+E^2*x+E^3*y) (q : c/E^3∈O) :
    z=0 ∧ Reduces O x 0 := by
  rw [hc,hb,mul_zero,add_zero,ha] at q
  have w := trim (j:=1) se ne co vx vy q
  refine ⟨?_,tiny_quotient se ne (by decide : 0<1) w⟩
  apply (map_eq_zero (putConstant co)).mp
  have e2 := se.pow 2
  have e3 := se.pow 3
  rw [zero_pow (by decide : 2≠0)] at e2
  rw [zero_pow (by decide : 3≠0)] at e3
  have eq := (((co.specialize z).add (smulW1f e2 vx)).add (smulW1f e3 vy)).unique
    (tiny_quotient se ne (by decide : 0<3) q)
  rwa [add_zero,add_zero] at eq


theorem pushOrigin {F G : Type} [Field F] [Field G] (φ : F→+*G)
    (a b l k p r m0 m2 f0 f2 χ : F) :
    valOriginGlint (φ a) (φ b) (φ l) (φ k) (φ p) (φ r) (φ m0) (φ m2) (φ f0) (φ f2) (φ χ)=
    φ (valOriginGlint a b l k p r m0 m2 f0 f2 χ) := by
  unfold valOriginGlint
  simp only [map_zero,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]

theorem pushRel {F G : Type} [Field F] [Field G] (φ : F→+*G)
    (a b m1 f1 f3 : F) (χ : G) (z : a*f1-3*a*m1-b*f3=0) :
    valRelGlint (φ a) (φ b) (φ m1) (φ f1) (φ f3) χ=0 := by
  unfold valRelGlint
  have v := congrArg φ z
  simp only [map_sub,map_mul,map_ofNat,map_zero] at v
  exact mul_eq_zero.mpr (Or.inr v)

theorem relRead (s : Site h r O χ) : eqRelGlint.read (secondSlots h r χ)=0 :=
  (actualRelGlint h r χ).trans (pushRel realInclusion m.a m.b (r.m₂ 1) (r.f₃ 1) (r.f₃ 3)
    (turn χ) s.rel)

theorem originRead (h : Ready u m) (r : Remaining) (χ : ℂ) :
    eqOriginGlint.read (secondSlots h r χ)=turn
      (valOriginGlint (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ)
      ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ) ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ) χ) :=
  (actualOriginGlint h r χ).trans (pushOrigin (algebraMap ℂ K) (m.a:ℂ) (m.b:ℂ)
    (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ)
    ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ) χ)

theorem glint (s : Site h r O χ) (rows : FieldRows h r) :
    valOriginGlint (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ)
      ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ) ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ) χ=0 ∧
    Reduces O (eqGlint.read (secondSlots h r χ)) 0 := by
  have ne := s.clock.ne
  have rem := measuredG s.spot ne s rows
  exact three s.clock.se ne s.co (member (s.bounds rows) eqGlint)
    (member (s.bounds rows) eqTailGlint) (originRead h r χ) (relRead s) (actualPackGlint s) rem

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
