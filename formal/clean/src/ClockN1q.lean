import FinalN1p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

noncomputable def bendN1q (h : Ready u m) (e : K) := e^2*k h^2+4
noncomputable def corrN1q (h : Ready u m) (e : K) := e^2*δ (X h)-1

variable {e : K}

theorem clockN1q (g : MovingW0j h O e 1) :
    e*δ (bendN1q h e)=(8-2*bendN1q h e)*corrN1q h e ∧
    e*δ (corrN1q h e)=e^3*δ (δ (X h))-2*(e^2*δ (X h))^2 := by
  have de : δ e = -e^2*δ (X h) := by
    rw [eq_inv_of_mul_eq_one_left g.one,Derivation.leibniz_inv,smul_eq_mul]
  have dk : e*δ (k h)=k h := by
    have a := g.one
    rw [X,←mul_div_assoc] at a
    exact (div_eq_one_iff_eq (inc_ne (curvature_nonzero h))).mp a
  have d4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  unfold bendN1q corrN1q
  simp only [map_sub,map_add,d4,Derivation.leibniz,Derivation.leibniz_pow,
    nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,de]
  constructor
  · linear_combination 2*e^2*k h*dk
  · have d1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
    rw [d1];ring

theorem smallN1q (g : MovingW0j h O e 1) {d : ResidueField O}
    (md : Reduces O (X h/k h) d) (sq : d^2= -(1/4)) :
    Reduces O (bendN1q h e) 0 ∧ Reduces O (corrN1q h e) 0 ∧
    bendN1q h e∈intrinsic h ∧ corrN1q h e∈intrinsic h := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  have nd : d≠0 := by intro a;rw [a] at sq;norm_num at sq
  have b := ((Reduces.one O).div (md.pow 2) (pow_ne_zero 2 nd)).add four
  rw [sq,show (1:ResidueField O)/ -(1/4)+4=0 by norm_num] at b
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have r := (xjetsW1i h g.still g.me g.ne g.one g.de).1.sub (Reduces.one O)
  rw [sub_self] at r
  refine ⟨?_,r,add_mem (mul_mem (pow_mem g.me 2) (pow_mem (intrinsic_jets h 0).1 2))
    (natCast_mem (intrinsic h) 4),sub_mem (mul_mem (pow_mem g.me 2)
      (intrinsic_stable h _ (l (first_coords h).2.2.2))) (intrinsic h).one_mem⟩
  convert b using 1
  rw [bendN1q,eq_inv_of_mul_eq_one_left g.one,one_div,←inv_pow,inv_div,div_eq_inv_mul]
  ring

end QSR.Integration.Ord.AxisField.Lower
