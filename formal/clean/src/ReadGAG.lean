import CodeGAG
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


theorem readG {a t p f j s z z1 z2 z3 u : K} {a₀ t₀ : ResidueField O}
    (ra : Reduces O a a₀) (rt : Reduces O t t₀) (rp : Reduces O p (-2))
    (rf : Reduces O f 8) (rj : Reduces O j (-48)) (rz : Reduces O z 1)
    (rz1 : Reduces O z1 2) (rz2 : Reduces O z2 0) (rz3 : Reduces O z3 0) :
    Reduces O (corrG a t p f j s z z1 z2 z3 u) 0 := by
  have t' := ((((((((CubicI.num O 960).mul (ra.pow 2)).mul (rt.mul ((rp.pow 2).mul (rz.pow 2)))).neg).add
     (((CubicI.num O 2496).mul (ra.pow 2)).mul (rt.mul (rp.mul (rz.pow 2))))).add
     (((((CubicI.num O 1696).mul ((ra.pow 2).mul rt)).mul (rp.mul (rz.mul rz1))).neg).add
     ((((CubicI.num O 96).mul ((ra.pow 2).mul rt)).mul (rp.mul (rz.mul rz2))).neg))).add
     ((((((CubicI.num O 240).mul (ra.pow 2)).mul (rt.mul (rp.mul (rz1.pow 2)))).neg).add
     (((CubicI.num O 384).mul (ra.pow 2)).mul (rt.mul (rf.mul (rz.pow 2))))).add
     (((((CubicI.num O 528).mul ((ra.pow 2).mul rt)).mul (rf.mul (rz.mul rz1))).neg).add
     ((((CubicI.num O 192).mul (ra.pow 2)).mul (rt.mul (rj.mul (rz.pow 2)))).neg)))).add
     (((((((CubicI.num O 2304).mul (ra.pow 2)).mul (rt.mul (rz.pow 2))).neg).add
     (((CubicI.num O 2208).mul (ra.pow 2)).mul (rt.mul (rz.mul rz1)))).add
     (((((CubicI.num O 976).mul (ra.pow 2)).mul (rt.mul (rz.mul rz2))).neg).add
     (((CubicI.num O 416).mul (ra.pow 2)).mul (rt.mul (rz.mul rz3))))).add
     ((((((CubicI.num O 1456).mul (ra.pow 2)).mul (rt.mul (rz1.pow 2))).neg).add
     (((CubicI.num O 720).mul (ra.pow 2)).mul (rt.mul (rz1.mul rz2)))).add
     ((((CubicI.num O 48).mul (ra.pow 2)).mul (rt.mul (rz1.mul rz3))).add
     (((CubicI.num O 48).mul (ra.pow 2)).mul (rt.mul (rz2.pow 2)))))))
  unfold corrG
  convert t' using 1 <;> push_cast <;> ring

theorem bridgeG (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : FitsAG h O r η σ) (co : ConstantsIn O)
    {z : K} (hα : σ 9=η*z) (nz : z≠0) (iz : z⁻¹∈O)
    (small : Reduces O (corrG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) 0) :
    Tiny134 O (σ 9) (leadG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) := by
  have a := fitScaled hα nz iz (tinyG2j r rows co st g hw hu ht)
  rw [weightG2j] at a
  have q := hσ.side.sound checkedG
  rw [pow_zero,mul_one,diffG,subHW1j_eval,mul_evalHW1j,
    add_evalHW1j,mul_evalHW1j,atom_evalHW1j] at q
  have u := strip2j hσ.side.ng (l:=(leadCodeG.eval σ)) (c:=(corrCodeG.eval σ))
      (q:=(scaledRawG.eval σ)) (O:=O) (by
        rw [scaledRawG_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rw [leadCodeG_eval,corrCodeG_eval] at u
  have z0 : Tiny134 O (σ 9) (σ 9*corrG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13)) := by
    change Reduces O ((σ 9*corrG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13))/σ 9) 0
    rw [mul_div_cancel_left₀ _ hσ.side.ng]
    exact small
  simpa only [add_sub_cancel_right] using u.sub z0


end QSR.Integration.Ord.AxisField.Lower.OriginAG
