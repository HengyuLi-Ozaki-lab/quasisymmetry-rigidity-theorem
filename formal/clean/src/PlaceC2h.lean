import MoveC2h
import BezC2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {p t m e : F} {P T M E : ResidueField O}

theorem rejectC2h [Algebra ℂ F] (tr : Transcendental ℂ p)
    (f : obs2h p t m e=0) (a : C2h p t=0) (d : Cd2h p t m e=0) (dd : Cdd2h p t m e=0) :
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
    have bad := movCrev2h hp hi
    rw [Crev_eq2h nt a] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [Crev2h] at eq
  obtain ⟨T,ht⟩ : ∃ T, Reduces W t T := ⟨_,Reduces.self (⟨_,mt⟩ : W)⟩
  have ha := movC2h hp ht
  rw [a] at ha
  have ta := ha.unique (Reduces.zero W)
  obtain ⟨ua,un⟩ := Cunits2h ta
  have hn := movCN2h hp ht
  have hl := movCL2h hp ht
  have hr := hl.neg.div hn un
  rw [show -CL2h p t / CN2h p t=m by
    apply (div_eq_iff (hn.nonzero un)).mpr
    linear_combination -Ceq2h f d] at hr
  have hd := movCd2h hp ht hr (Reduces.zero W)
  have hv := movCA2h hp ht
  have he := hd.neg.div hv ua
  rw [show -Cd2h p t m 0 / CA2h p t=e by
    apply (div_eq_iff (hv.nonzero ua)).mpr
    unfold Cd2h CA2h
    unfold Cd2h at d
    linear_combination -d] at he
  have hg := movCd2h hp ht hr he
  have hj := movCdd2h hp ht hr he
  have hf := movobsC2h hp ht hr he
  rw [d] at hg
  rw [dd] at hj
  rw [f] at hf
  exact Cbad2h ta (hg.unique (Reduces.zero W)) (hj.unique (Reduces.zero W)) (hf.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
