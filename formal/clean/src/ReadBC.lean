import StepsBC
import DerivativeAZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PivotBC
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV

variable {z U₀ Z₀ K₁ P₀ c₀ a R S h₁ k₁ r d e₁ : K}
variable {a₀ R₀ S₀ k₀ H c₁ d₀ d₁ : ResidueField O}

theorem trim (co : ConstantsIn O)
    (mz : z∈intrinsic h) (mu : U₀∈intrinsic h) (ms : Z₀∈intrinsic h)
    (rz : Reduces O z 2) (ru : Reduces O U₀ 0) (rs : Reduces O Z₀ 0) :
    remB z U₀ Z₀ ∈ intrinsic h ∧ Reduces O (remB z U₀ Z₀) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have eight : Reduces O 8 8 := by simpa using num O 8
  unfold remB
  have n2 := ofNat_mem (intrinsic h) 2
  constructor
  · exact div_mem (neg_mem (add_mem (mul_mem (mul_mem n2 (add_mem mz n2)) mu)
      (mul_mem (add_mem mz (ofNat_mem _ 8)) ms))) (ofNat_mem _ 4)
  · simpa only [mul_zero,zero_add,neg_zero,zero_div] using
      ((((two.mul (rz.add two)).mul ru).add ((rz.add eight).mul rs)).neg.div four
        (show (4 : ResidueField O)≠0 by norm_num))

theorem vanish (co : ConstantsIn O) (g : Tangent69 h O η)
    (mz : z∈intrinsic h) (mu : U₀∈intrinsic h) (ms : Z₀∈intrinsic h) (mk : K₁∈intrinsic h)
    (mr : r∈intrinsic h)
    (rz : Reduces O z 2) (ru : Reduces O U₀ 0) (rs : Reduces O Z₀ 0)
    (rk : Reduces O K₁ 0) (rr : Reduces O r 0) :
    let y := lag η z r U₀ Z₀ K₁
    Reduces O y 0 ∧ Reduces O (η*δ y) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have eight : Reduces O 8 8 := by simpa using num O 8
  have dr := g.ideal r mr rr
  have yl : Reduces O (lag η z r U₀ Z₀ K₁) 0 := by
    unfold lag
    simpa only [mul_zero,zero_add,zero_div] using
      (((((dr.add ((eight.sub rz).mul rr)).add (two.mul ru)).add rs).add (four.mul rk)).div four
        (show (4 : ResidueField O)≠0 by norm_num))
  have my : lag η z r U₀ Z₀ K₁ ∈ intrinsic h := by
    unfold lag
    have md := mul_mem g.inside (intrinsic_stable h _ mr)
    have n4 := ofNat_mem (intrinsic h) 4
    exact div_mem (add_mem (add_mem (add_mem (add_mem md (mul_mem
      (sub_mem (ofNat_mem _ 8) mz) mr)) (mul_mem (ofNat_mem _ 2) mu)) ms) (mul_mem n4 mk)) n4
  exact ⟨yl,g.ideal _ my yl⟩

theorem derive (co : ConstantsIn O) (g : Tangent69 h O η)
    (mp : P₀ ∈ intrinsic h) (mc : c₀ ∈ intrinsic h) (ma : a ∈ intrinsic h)
    (mr : r ∈ intrinsic h) (ms : S ∈ intrinsic h) (mR : R ∈ intrinsic h)
    (rp : Reduces O P₀ (-2)) (rc : Reduces O c₀ c) (ra : Reduces O a a₀)
    (rr : Reduces O r 0) (rs : Reduces O S S₀) (rR : Reduces O R R₀) :
    ∃ c₁ d₀ d₁ : ResidueField O,
      Pair74 h O η 1 c c₁ ∧
      4*d₀=c₁+10*c-S₀+4*R₀ ∧
      Pair74 h O η 1 d₀ d₁ ∧
      Reduces O (middle η P₀ c₀ a r S R) d₀ ∧
      Reduces O (η*δ (middle η P₀ c₀ a r S R)) d₁ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa using num O 4
  have eight : Reduces O 8 8 := by simpa using num O 8
  have nf : (4:ResidueField O)≠0 := by norm_num
  obtain ⟨c₁,pc,dc⟩ := ThirdAZ.derivativeLift g mc rc
  have mu : middle η P₀ c₀ a r S R ∈ intrinsic h := by
    unfold middle
    have md := mul_mem g.inside (intrinsic_stable h _ mc)
    have n4 := ofNat_mem (intrinsic h) 4
    exact div_mem (add_mem (sub_mem (add_mem (add_mem md (mul_mem
      (sub_mem (ofNat_mem _ 8) mp) mc)) (mul_mem ma mr)) ms) (mul_mem n4 mR)) n4
  have rd := ((((dc.add ((eight.sub rp).mul rc)).add (ra.mul rr)).sub rs).add (four.mul rR)).div four nf
  obtain ⟨d₁,pd,dd⟩ := ThirdAZ.derivativeLift g mu rd
  refine ⟨c₁,_,d₁,pc,?_,pd,rd,dd⟩
  rw [mul_div_cancel₀ _ nf]
  ring

end QSR.Integration.Ord.AxisField.Lower.PivotBC
