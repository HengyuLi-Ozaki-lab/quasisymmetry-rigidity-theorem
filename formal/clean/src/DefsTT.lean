import FinalTP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTT
open FaceZ





variable {F G : Type} [Field F] [Field G]

structure Labels (L : ℕ→F) (X H l D M N : F) : Prop where
  k : L 3*L 5=H
  lam : L 3*L 4=l
  p : L 6=1+(X-4+l)/2
  q : L 7=0
  r : L 3*L 8/L 2=(X-4+l)/2
  m0 : L 9=(5-3*X/2-l+H-l)/2-L 3*L 11/L 2
  f0 : L 12=(7-3*H)/6+D-2*(L 3*L 11/L 2)+3*(5-3*X/2-l+H-l)/2
  f1 : L 13=3*L 10+L 3*L 15/L 2
  f2 : L 3*L 14/L 2=D+4*(L 3*L 11/L 2)
  n : L 3^2*L 16=N
  mass : L 2*L 3^3=M

theorem Labels.map {L : ℕ→F} {X H l D M N : F}
    (g : Labels L X H l D M N) (φ : F→+*G) :
    Labels (fun i => φ (L i)) (φ X) (φ H) (φ l) (φ D) (φ M) (φ N) := by
  constructor
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.k
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.lam
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.p
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.q
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.r
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.m0
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.f0
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.f1
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.f2
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.n
  · simpa only [map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,map_zero]
      using congrArg φ g.mass

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
