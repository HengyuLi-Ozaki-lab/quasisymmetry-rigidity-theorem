import MotionAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI
variable {a b r z x y N : K} {A U C L₀ J : ResidueField O}

variable {F : Type} [_root_.Field F]
noncomputable def ax (n t w L j : F) :=
  (-4*j-48*L-t+13*w+(3*t-30*w)/n+4*t/n^2)/2

noncomputable def ay (n t w L j : F) :=
  -4*j-48*L-3*t+13*w+(t-30*w)/n+4*t/n^2

theorem part (co : ConstantsIn O) (nn : n≠0)
    (dn : Pair74 h O η 1 n (n*(2-n))) (dt : Pair74 h O η 1 t (4*t))
    (dw : Pair74 h O η 1 w 0) (dl : Pair74 h O η 1 L₀ (-8*L₀))
    (dj : Pair74 h O η 1 J 0) (pe : Pair74 h O η N 1 2) :
    Pair74 h O η N (ax n t w L₀ J)
      (ay n t w L₀ J + 6*n*(-mu n t w L₀/(4*n^2))) ∧
    Pair74 h O η N (ay n t w L₀ J)
      ((2*n-8)*ax n t w L₀ J+(6-n)*ay n t w L₀ J+qu n t/4+
        12*n*(-mu n t w L₀/(4*n^2))) ∧
    ax n t w L₀ J*(-8*n^2-96*n+96)+ay n t w L₀ J*(4*n^2+24*n-48)=bu n t w L₀ J := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pn := CubicI.pn h O η
  have one : Pair74 h O η 1 1 0 := by simpa using pn 1
  have half : Pair74 h O η 1 ((2:ResidueField O)⁻¹) 0 := by
    simpa only [map_inv₀,map_ofNat] using Pair74.cst co ((2:ℂ)⁻¹)
  have inv : Pair74 h O η 1 n⁻¹ ((n-2)*n⁻¹) := by
    convert divPair79 one dn nn using 1 <;> field_simp <;> ring
  have head := (negPair74 ((pn 4).times dj)).add (negPair74 ((pn 48).times dl))
  have tail := ((pn 13).times dw).add ((((pn 4).times dt).times inv).times inv)
  have extra := negPair74 ((pn 30).times dw)
  have a := ((head.add (negPair74 dt)).add tail).add ((((pn 3).times dt).add extra).times inv)
  have b := ((head.add (negPair74 ((pn 3).times dt))).add tail).add ((dt.add extra).times inv)
  unfold ax ay mu qu bu
  refine ⟨?_,?_,?_⟩
  · convert (half.times a).times pe using 1 <;> push_cast <;> field_simp <;> ring
  · convert b.times pe using 1 <;> push_cast <;> field_simp <;> ring_nf
    have ii : n^6*n⁻¹^6=1 := by rw [←mul_pow,mul_inv_cancel₀ nn,one_pow]
    linear_combination (128*n^3*t-96*n^4*t-960*n^4*w-128*n^5*J-1536*n^5*L₀-192*n^5*t+416*n^5*w+32*n^6*t)*ii
  · field_simp
    ring_nf
    field_simp [nn]
    ring

end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
