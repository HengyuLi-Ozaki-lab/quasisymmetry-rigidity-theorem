import LayerTB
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
namespace CommonTB
open FaceZ





structure Data (O : ValuationSubring K) (scale ρ ss Z I a b l p r w x d e g t f j o s2 s1 s3 : K)
    (V D Y Q i₀ a₀ b₀ l₀ p₀ r₀ : ResidueField O) : Prop where
  i2 : I^2= -1
  j2 : i₀^2= -1
  ra : Layer O scale ρ a (a) (0) (a₀) (0)
  rb : Layer O scale ρ b (b) (0) (b₀) (0)
  rl : Layer O scale ρ l (l) (0) (l₀) (0)
  rp : Layer O scale ρ p (p) (0) (p₀) (0)
  rr : Layer O scale ρ r (r) (0) (r₀) (0)
  rw : Layer O scale ρ w (Z) (-I*a*ss^3) (-V) (0)
  rx : Layer O scale ρ x (x) (0) (1) (0)
  rd : Layer O scale ρ d (d) (0) (V) (0)
  re : Layer O scale ρ e (e) (0) (2*V^2) (0)
  rg : Layer O scale ρ g (g) (0) (6*V^3) (0)
  rt : Layer O scale ρ t (I*(Z - x)) (l*ss/2) (-i₀*V - i₀) (Y)
  rf : Layer O scale ρ f (I*(-Z^2 - d)) (0) (-i₀*V^2 - i₀*V) (D*Y)
  rj : Layer O scale ρ j (I*(2*Z^3 - e)) (0) (-2*i₀*V^3 - 2*i₀*V^2) (D*Y*(D + V))
  ro : Layer O scale ρ o (I*(-6*Z^4 - g)) (0) (-6*i₀*V^4 - 6*i₀*V^3) (D*Y*(D + V)*(D + 2*V))
  rs2 : Layer O scale ρ s2 (0) (0) (0) (Q)
  rs1 : Layer O scale ρ s1 (0) (ss) (0) (0)
  rs3 : Layer O scale ρ s3 (0) (ss^3) (0) (0)

variable {scale ρ ss Z I a b l p r w x d e g t f j o s2 s1 s3 : K}
  {V D Y Q i₀ a₀ b₀ l₀ p₀ r₀ : ResidueField O}

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
