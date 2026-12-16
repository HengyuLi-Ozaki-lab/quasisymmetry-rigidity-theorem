import CodePAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem readP {a t p f j s z z1 z2 z3 u : K} {a₀ t₀ : ResidueField O}
    (ra : Reduces O a a₀) (rt : Reduces O t t₀) (rp : Reduces O p (-2))
    (rf : Reduces O f 8) (rj : Reduces O j (-48)) (rz : Reduces O z 1)
    (rz1 : Reduces O z1 2) (rz2 : Reduces O z2 0) (rz3 : Reduces O z3 0) :
    Reduces O (corrP a t p f j s z z1 z2 z3 u) 0 := by
  have t' := (((((CubicI.num O 8).mul rt).mul (rz.mul rz1)).neg).add
     ((((CubicI.num O 4).mul rt).mul (rz.mul rz2)).add
     ((CubicI.num O 4).mul (rt.mul (rz1.pow 2)))))
  unfold corrP
  convert t' using 1 <;> push_cast <;> ring

theorem bridgeP (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : FitsAG h O r η σ) (co : ConstantsIn O)
    {z : K} (hα : σ 9=η*z) (nz : z≠0) (iz : z⁻¹∈O)
    (small : Reduces O (corrP (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) 0) :
    Tiny134 O (σ 9) (leadP (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) := by
  have a := fitScaled hα nz iz (tinyP2j r rows co st g hw hu ht)
  rw [weightP2j] at a
  have q := hσ.side.sound checkedP
  rw [pow_zero,mul_one,diffP,subHW1j_eval,mul_evalHW1j,
    add_evalHW1j,mul_evalHW1j,atom_evalHW1j] at q
  have u := strip2j hσ.side.ng (l:=(leadCodeP.eval σ)) (c:=(corrCodeP.eval σ))
      (q:=(scaledRawP.eval σ)) (O:=O) (by
        rw [scaledRawP_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rw [leadCodeP_eval,corrCodeP_eval] at u
  have z0 : Tiny134 O (σ 9) (σ 9*corrP (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) := by
    rw [Tiny134,mul_div_cancel_left₀ _ hσ.side.ng]
    exact small
  simpa only [add_sub_cancel_right] using u.sub z0


end QSR.Integration.Ord.AxisField.Lower.OriginAG
