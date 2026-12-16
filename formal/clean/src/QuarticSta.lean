import BalanceSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

section
variable {E : Type} [_root_.Field E] [CharZero E]

noncomputable def pol (d A x : E) : E :=
  -(x^2+d)^2+4*(x+1)*(x^2+d)-2*A
noncomputable def slope (d b : E) := (1-b)*(b^2+d)+2*b*(b+1)
noncomputable def rem (d x b : E) :=
  -x^2-2*b*x-3*b^2+4*x+8*b+4-2*d

theorem atRoot (d A x b : E) :
    pol d A x = pol d A b+4*(x-b)*slope d b+(x-b)^2*rem d x b := by
  unfold pol slope rem
  ring

theorem doubleRoot (d A b : E) (h : pol d A b=0) (s : slope d b=0)
    (k : A+d-b^2-2*b=0) : A=0 := by
  unfold pol at h
  unfold slope at s
  have z : A=(b-2)*(b^2+d) := by linear_combination s+k
  have q : (b^2+d)*(2*(b+4)-(b^2+d))=0 := by linear_combination h+2*z
  rcases mul_eq_zero.mp q with g|g
  · rw [z,g,mul_zero]
  · have t : 4*(2-b)=0 := by linear_combination s+(1-b)*g
    rw [z,show b-2=0 by linear_combination -t/4,zero_mul]
end

theorem atDouble {F : K} (c : K) (nc : c≠0)
    (d A b : ℝ) (tr : Transcendental ℂ F) {J : K}
    (reg : ∀ O : ValuationSubring K, ConstantsIn O → F∈O → J∈O)
    (rel : c*pol (realInclusion d) (realInclusion A) F=(F-realInclusion b)^2*J^2)
    (ic : ∀ O : ValuationSubring K, ConstantsIn O → c⁻¹∈O)
    (n : A≠0) (eq : A+d-b^2-2*b=0) : False := by
  let D := realInclusion d
  let A' := realInclusion A
  let B := realInclusion b
  obtain ⟨non,O,co,s⟩ := finite_fibre tr (b:ℂ)
  change F-B≠0 at non
  change Reduces O (F-B) 0 at s
  have mi : F∈O := by
    have y := sum (as_member s) (regular co b)
    change F-B+B∈O at y
    rwa [sub_add_cancel] at y
  have k := reg O co mi
  have i : rem D F B∈O := by
    have h4 := numeral co 4
    have h8 := numeral co 8
    have h2 := numeral co 2
    have h3 := numeral co 3
    have md : D∈O := regular co d
    have mb : B∈O := regular co b
    unfold rem
    repeat' first | assumption | apply minus | apply pwr | apply dif | apply sum | apply prod
  have p : pol D A' F=(F-B)^2*(c⁻¹*J^2) := by
    apply mul_left_cancel₀ nc
    rw [rel,mul_left_comm c,mul_inv_cancel_left₀ nc]
  rw [atRoot _ _ _ B] at p
  have md : D∈O := regular co d
  have mb : B∈O := regular co b
  have sl : slope D B∈O := by
    have h2 := numeral co 2
    have one := O.one_mem
    unfold slope
    repeat' first | assumption | apply pwr | apply dif | apply sum | apply prod
  let Y := c⁻¹*J^2-rem D F B
  have y : Y∈O := dif (prod (ic O co) (pwr k)) i
  have cz (v : ℝ) (h0 : Reduces O (realInclusion v) 0) : v=0 := by
    apply Complex.ofReal_injective
    apply (putConstant co).injective
    rw [Complex.ofReal_zero,map_zero]
    exact (co.specialize (v:ℂ)).unique h0
  have root : pol d A b=0 := by
    apply cz
    have t := smulW1f s (dif (prod (as_member s) y) (prod (numeral co 4) sl))
    have a : pol D A' B = (F-B)*((F-B)*Y-4*slope D B) := by
      unfold Y
      linear_combination p
    rw [←a] at t
    simpa only [pol,D,A',B,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat] using t
  have rr := congrArg realInclusion root
  simp only [pol,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat,map_zero] at rr
  have z : pol D A' B=0 := rr
  rw [z] at p
  have j : slope D B=(F-B)*((4:K)⁻¹*Y) := by
    apply mul_left_cancel₀ non
    unfold Y
    linear_combination p/4
  have tt := smulW1f s (prod (reciprocal co 4) y)
  rw [←j] at tt
  refine n (doubleRoot d A b root (cz _ ?_) eq)
  simpa only [slope,D,B,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] using tt

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
