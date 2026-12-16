import MoveH2h
import BezH2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {p t m e : F} {P T M E : ResidueField O}

theorem rejectH2h [Algebra ℂ F] (tr : Transcendental ℂ p)
    (f : obs2h p t m e=0) (a : H2h p t=0) (d : Hd2h p t m e=0) (dd : Hdd2h p t m e=0) :
    False := by
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => p) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨W,lo,w⟩ := place_center ind (fun _ => 9)
  change ConstantsIn W at lo
  have hp : Reduces W p 9 := by
    rw [← map_ofNat (putConstant lo) 9]
    exact lo.shift (w ())
  letI : CharZero (ResidueField W) := lo.characteristic
  have mt : t ∈ W := by
    by_contra out
    have nt : t≠0 := by intro eq; exact out (eq.symm ▸ W.zero_mem)
    obtain ⟨v,one,_,sm⟩ := pole_inverse out
    have hi : Reduces W t⁻¹ 0 := ⟨v,eq_inv_of_mul_eq_one_left one,sm⟩
    have bad := movHrev2h hp hi
    rw [Hrev_eq2h nt a] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [Hrev2h] at eq
  obtain ⟨T,ht⟩ : ∃ T, Reduces W t T := ⟨_,Reduces.self (⟨_,mt⟩ : W)⟩
  have ha := movH2h hp ht
  rw [a] at ha
  have ta := ha.unique (Reduces.zero W)
  obtain ⟨ua,un⟩ := Hunits2h ta
  have hn := movHN2h hp ht
  have hl := movHL2h hp ht
  have hr := hl.neg.div hn un
  rw [show -HL2h p t / HN2h p t=m by
    apply (div_eq_iff (hn.nonzero un)).mpr
    linear_combination -Heq2h f d] at hr
  have hd := movHd2h hp ht hr (Reduces.zero W)
  have hv := movHA2h hp ht
  have he := hd.neg.div hv ua
  rw [show -Hd2h p t m 0 / HA2h p t=e by
    apply (div_eq_iff (hv.nonzero ua)).mpr
    unfold Hd2h HA2h
    unfold Hd2h at d
    linear_combination -d] at he
  have hg := movHd2h hp ht hr he
  have hj := movHdd2h hp ht hr he
  have hf := movobsH2h hp ht hr he
  rw [d] at hg
  rw [dd] at hj
  rw [f] at hf
  exact Hbad2h ta (hg.unique (Reduces.zero W)) (hj.unique (Reduces.zero W)) (hf.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
