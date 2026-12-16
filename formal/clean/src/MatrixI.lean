import CurveI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}

theorem pn (h : Ready u m) (O : ValuationSubring K) (η : K) (i : ℕ) :
    Pair74 h O η 1 (i:ResidueField O) 0 :=
  ⟨(i:K),natCast_mem _ _,by rw [one_mul];exact num O i,by rw [δ.map_natCast,mul_zero];exact Reduces.zero O⟩

theorem determinant (g : Tangent69 h O η) (co : ConstantsIn O) (nn : n≠0)
    (rz : Pair74 h O η 1 n (n*(2-n)))
    (pa : Pair74 h O η N A (C*(36*n^3 - 576*n^2) + U))
    (pb : Pair74 h O η N U (A*(2*n - 8) + C*(12*n^4 + 552*n^3 - 1152*n^2) + U*(6 - n)))
    (pc : Pair74 h O η N C (3*C*n))
    (l : A*(-8*n^2 - 96*n + 96) + C*(-48*n^5 - 864*n^4 - 2304*n^3) + U*(4*n^2 + 24*n - 48)=0) : A=0 ∧ U=0 ∧ C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have p1 : Pair74 h O η N (A*(-8*n^2 - 96*n + 96) + C*(-48*n^5 - 864*n^4 - 2304*n^3) + U*(4*n^2 + 24*n - 48)) (A*(24*n^3 + 80*n^2 - 480*n + 384) + C*(144*n^6 + 2592*n^5 + 2304*n^4 - 9216*n^3) + U*(-12*n^3 - 16*n^2 + 144*n - 192)) := by
    convert (((((pn h O η 96).add (((negPair74 (pn h O η 96)).times rz).add ((negPair74 (pn h O η 8)).times (rz.times rz)))).times pa).add (((negPair74 (pn h O η 48)).add (((pn h O η 4).times (rz.times rz)).add ((pn h O η 24).times rz))).times pb)).add ((((negPair74 (pn h O η 2304)).times (rz.times (rz.times rz))).add (((negPair74 (pn h O η 864)).times ((rz.times rz).times (rz.times rz))).add ((negPair74 (pn h O η 48)).times ((rz.times rz).times (rz.times (rz.times rz)))))).times pc)) using 1 <;> push_cast <;> ring
  have h1 := p1.zero g l
  have p2 : Pair74 h O η N (A*(24*n^3 + 80*n^2 - 480*n + 384) + C*(144*n^6 + 2592*n^5 + 2304*n^4 - 9216*n^3) + U*(-12*n^3 - 16*n^2 + 144*n - 192)) (A*(-96*n^4 + 48*n^3 + 1216*n^2 - 2496*n + 1536) + C*(-576*n^7 - 9408*n^6 + 19392*n^5 + 50688*n^4 - 36864*n^3) + U*(48*n^4 - 72*n^3 - 368*n^2 + 864*n - 768)) := by
    convert ((((((pn h O η 384).add ((negPair74 (pn h O η 480)).times rz)).add (((pn h O η 24).times (rz.times (rz.times rz))).add ((pn h O η 80).times (rz.times rz)))).times pa).add ((((negPair74 (pn h O η 192)).add ((negPair74 (pn h O η 16)).times (rz.times rz))).add (((negPair74 (pn h O η 12)).times (rz.times (rz.times rz))).add ((pn h O η 144).times rz))).times pb)).add (((((negPair74 (pn h O η 9216)).times (rz.times (rz.times rz))).add ((pn h O η 144).times ((rz.times (rz.times rz)).times (rz.times (rz.times rz))))).add (((pn h O η 2304).times ((rz.times rz).times (rz.times rz))).add ((pn h O η 2592).times ((rz.times rz).times (rz.times (rz.times rz)))))).times pc)) using 1 <;> push_cast <;> ring
  have h2 := p2.zero g h1
  have nd : (1880064:ResidueField O)*n^9≠0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ nn)
  refine ⟨?_,?_,?_⟩
  · apply (mul_eq_zero.mp (show (1880064:ResidueField O)*n^9*A=0 from by
      linear_combination (8064*n^9 - 36096*n^8 - 724992*n^7 + 2285568*n^6 + 774144*n^5 - 5308416*n^4) * l + (13440*n^8 + 89856*n^7 - 677376*n^6 + 1990656*n^4) * h1 + (2688*n^7 + 29952*n^6 - 27648*n^5 - 165888*n^4) * h2)).resolve_left nd
  · apply (mul_eq_zero.mp (show (1880064:ResidueField O)*n^9*U=0 from by
      linear_combination (29952*n^9 + 89088*n^8 - 3274752*n^7 + 5861376*n^6 + 6856704*n^5 - 10616832*n^4) * l + (49920*n^8 + 571392*n^7 - 2128896*n^6 - 1990656*n^5 + 3981312*n^4) * h1 + (9984*n^7 + 152064*n^6 + 110592*n^5 - 331776*n^4) * h2)).resolve_left nd
  · apply (mul_eq_zero.mp (show (1880064:ResidueField O)*n^9*C=0 from by
      linear_combination (1152*n^6 - 8448*n^5 + 8448*n^4 + 12288*n^3) * l + (1920*n^5 - 3840*n^4 - 4608*n^3) * h1 + (384*n^4 + 384*n^3) * h2)).resolve_left nd
end QSR.Integration.Ord.AxisField.Lower.CubicI
