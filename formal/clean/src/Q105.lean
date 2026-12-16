import Data105

/-! Differentiate q before dividing by the chosen scale. This leaves
the scale untouched even when its leading direction is not fixed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000
set_option maxRecDepth 14000

theorem q105 {O : ValuationSubring K} (co : ConstantsIn O)
    {ρ E T V G σ : K} {z g : ResidueField O}
    (s : Seed105 O ρ E T V G σ z g) (b : Base105 O ρ E T V G σ z g) :
    Reduces O (ρ*δ (G*(V-1)/E)/σ) (-3*z-2*g) := by
  let B := V+T+G
  let P := V-1
  let X := (ρ*δ T-(-(1+T)*B+T*G))/E
  let Y := (ρ*δ B-(-(1+T+2*P)*B))/E
  let Z := (ρ*δ G-(-(P+T)*G))/E
  have flow : ρ*δ (G*(V-1)/E) =
      G*P/E*(-(1+T)-2*B+G)+Z*P+G*(Y-X-Z) := by
    have one : δ (1:K) = 0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
    rw [deriv_div δ _ _ s.ne,← mul_div_assoc,mul_sub,mul_left_comm ρ (G*(V-1)),s.rate]
    dsimp only [X,Y,Z,P,B]
    simp only [Derivation.leibniz,smul_eq_mul,map_sub,map_add,one]
    field_simp [s.ne]
    ring
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨rx,ry,rz,_⟩ := s.sol
  have lead := b.sq.mul ((s.sz.neg.sub (two.mul b.sb)).add s.sg)
  have out := (lead.add (rz.mul b.sp)).add (s.sg.mul ((ry.sub rx).sub rz))
  rw [flow]
  dsimp only [X,Y,Z,P,B]
  convert out using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
