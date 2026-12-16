import DefsBD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {z T W R L J U Z P V x y a d : K} {aa bb : ResidueField O}

theorem inLead (mz : z∈intrinsic h) (mt : T∈intrinsic h)
    (mw : W∈intrinsic h) (mr : R∈intrinsic h) (ml : L∈intrinsic h) (mj : J∈intrinsic h) :
    leadX z T W R L J∈intrinsic h ∧ leadY z T W R L J∈intrinsic h := by
  have c := sub_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 4)) mj)
    (mul_mem (ofNat_mem _ 48) ml)
  have f := mul_mem (ofNat_mem (intrinsic h) 13) mw
  have g := mul_mem (ofNat_mem (intrinsic h) 30) mw
  have b := div_mem (mul_mem (ofNat_mem (intrinsic h) 4) mt) (pow_mem mz 2)
  have d := mul_mem (ofNat_mem (intrinsic h) 3) mt
  have mx := add_mem (add_mem (add_mem (sub_mem c mt) f) (div_mem (sub_mem d g) mz)) b
  have my := add_mem (add_mem (add_mem (sub_mem c d) f) (div_mem (sub_mem mt g) mz)) b
  exact ⟨sub_mem (div_mem mx (ofNat_mem _ 2)) (mul_mem (mul_mem (ofNat_mem _ 6) mz) mr),
    sub_mem my (mul_mem (mul_mem (ofNat_mem _ 12) mz) mr)⟩

theorem inBalance (me : η∈intrinsic h) (mz : z∈intrinsic h)
    (mu : U∈intrinsic h) (mv : Z∈intrinsic h) :
    balance η z U Z∈intrinsic h := by
  have mx : Bx z∈intrinsic h :=
    add_mem (mul_mem (neg_mem (ofNat_mem _ 8)) (pow_mem mz 2))
      (add_mem (mul_mem (neg_mem (ofNat_mem _ 96)) mz) (ofNat_mem _ 96))
  have my : By z∈intrinsic h :=
    add_mem (mul_mem (ofNat_mem _ 4) (pow_mem mz 2))
      (add_mem (mul_mem (ofNat_mem _ 24) mz) (neg_mem (ofNat_mem _ 48)))
  exact div_mem (add_mem (mul_mem mx mu) (mul_mem my
    (add_mem mv (mul_mem (ofNat_mem _ 4) mu)))) (mul_mem (ofNat_mem _ 16) me)

theorem scale (ne : η≠0) (a b : K) : (a-η*b)/η^2=(a/η-b)/η := by
  rw [sq,←div_div,sub_div,mul_div_cancel_left₀ _ ne]

theorem zeroUV (ru : Reduces O x aa) (rv : Reduces O y (bb+4*aa))
    (ra : Reduces O a aa) (rb : Reduces O d bb) :
    Reduces O (x-a) 0 ∧ Reduces O (y-4*x-d) 0 := by
  have four : Reduces O 4 4 := by simpa using num O 4
  have U := ru.sub ra
  have Z := (rv.sub (four.mul ru)).sub rb
  rw [sub_self] at U
  rw [add_sub_cancel_right,sub_self] at Z
  exact ⟨U,Z⟩

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
