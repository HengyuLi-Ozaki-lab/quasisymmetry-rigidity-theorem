import ExactAZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ThirdAZ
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



variable {P z E T W L x m H r F : K}
  {a2 d1m d2mu X m₁ u l : ResidueField O}

theorem deriv (ne : η≠0) (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (em : (eqM2g P z E (η*δ z)/η-mu z T W L-η*m)/η^2=F) :
    md P z E (η*δ P) (η*δ z) (η*δ (η*δ z))/η =
      η*δ (mu z T W L)-P*mu z T W L+
      η*(η*δ m-2*P*m)+η^2*(η*δ F-3*P*F) := by
  have eq := (div_eq_iff ne).mp (ThirdAZ.expand ne em)
  rw [←Force2aa.derivative η P z E dE,mul_div_cancel_left₀ _ ne,eq]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,de]
  ring

theorem exactM (ne : η≠0) (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (em : (eqM2g P z E (η*δ z)/η-mu z T W L-η*m)/η^2=F)
    (a d : K) :
    (md P z E (η*δ P) (η*δ z) (η*δ (η*δ z))/η-dm z T W L-
      η*flowM z T W L x a d m H)/η^2 =
        (η*δ (mu z T W L)-(dm z T W L-2*mu z T W L)-η*dMu z T W L x a d)/η^2-
        (P+2-η*x)/η^2*mu z T W L+(η*δ m-H)/η-2*((P+2)/η)*m+η*δ F-3*P*F := by
  rw [deriv ne de dE em]
  unfold flowM
  apply mul_right_cancel₀ (pow_ne_zero 2 ne)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 ne)]
  generalize mu z T W L=μ
  generalize dm z T W L=Δ
  generalize dMu z T W L x a d=Γ
  field_simp <;> ring_nf <;> field_simp <;> ring

theorem inside (g : Tangent69 h O η)
    (mp : P∈intrinsic h) (mz : z∈intrinsic h) (me : E∈intrinsic h)
    (mt : T∈intrinsic h) (mw : W∈intrinsic h) (ml : L∈intrinsic h) (mr : m∈intrinsic h) :
    (eqM2g P z E (η*δ z)/η-mu z T W L-η*m)/η^2∈intrinsic h := by
  have mk := mul_mem g.inside (intrinsic_stable h _ mz)
  have mm : eqM2g P z E (η*δ z)∈intrinsic h :=
    sub_mem (add_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) mk) (mul_mem me mp))
      (mul_mem (ofNat_mem _ 4) (pow_mem mz 2))) (mul_mem (mul_mem (ofNat_mem _ 4) mz) mp))
      (mul_mem (ofNat_mem _ 8) mz)
  have mμ : mu z T W L∈intrinsic h := add_mem
    (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 128)) ml) mz)
      (mul_mem mt (add_mem mz (ofNat_mem _ 6))))
    (mul_mem mw (sub_mem (mul_mem (ofNat_mem _ 10) mz) (ofNat_mem _ 20)))
  exact div_mem (sub_mem (sub_mem (div_mem mm g.inside) mμ) (mul_mem g.inside mr)) (pow_mem g.inside 2)

theorem derivativeLift (g : Tangent69 h O η) (mF : F∈intrinsic h) (hF : Reduces O F u) :
    ∃ d, Pair74 h O η 1 u d ∧ Reduces O (η*δ F) d := by
  have dr := Reduces.self (⟨_,g.regular F mF (as_member hF)⟩ : O)
  exact ⟨_,⟨F,mF,by rw [one_mul];exact hF,by rw [one_mul];exact dr⟩,dr⟩

theorem readM (g : Tangent69 h O η)
    (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (em : (eqM2g P z E (η*δ z)/η-mu z T W L-η*m)/η^2=F)
    (mF : F∈intrinsic h) (rF : Reduces O F u)
    (a d : K) (rp : Reduces O P (-2)) (rx : Reduces O ((P+2)/η) X)
    (ra : Reduces O ((P+2-η*x)/η^2) a2)
    (rμ : Reduces O (mu z T W L) (mu n t w l)) (rm : Reduces O m m₁)
    (r1 : Reduces O ((η*δ m-H)/η) d1m)
    (r2 : Reduces O ((η*δ (mu z T W L)-(dm z T W L-2*mu z T W L)-η*dMu z T W L x a d)/η^2) d2mu) :
    ∃ b, Pair74 h O η 1 u b ∧
    Reduces O ((md P z E (η*δ P) (η*δ z) (η*δ (η*δ z))/η-dm z T W L-
      η*flowM z T W L x a d m H)/η^2) (md3 d2mu a2 (mu n t w l) d1m X m₁ b u) := by
  obtain ⟨b,pb,rb⟩ := derivativeLift g mF rF
  refine ⟨b,pb,?_⟩
  rw [exactM g.ne de dE em a d]
  unfold md3
  have two : Reduces O 2 2 := by simpa using num O 2
  have three : Reduces O 3 3 := by simpa using num O 3
  convert ((((r2.sub (ra.mul rμ)).add r1).sub ((two.mul rx).mul rm)).add rb).sub
    ((three.mul rp).mul rF) using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.ThirdAZ
