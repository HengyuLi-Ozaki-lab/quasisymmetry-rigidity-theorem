import WidthAS
import AttachAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e w : ResidueField O}

theorem gaps (a : Physical h s O r σ) (g : Tangent69 h O (X h)⁻¹)
    (chart : Chart h O s) (nz : z2g h s≠0)
    (hw : Reduces O (W h) w) (face : FaceW2 h O co v t p c q e)
    (hp : p= -2) (hq : q=0) :
    let τ := liftJet h s σ
    Reduces O (gap0.eval τ) 0 ∧ Reduces O (gap1.eval τ) 0 ∧ Reduces O (gap2.eval τ) 0 := by
  intro τ
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let S := algebraMap ℂ K s
  have de : Reduces O (δ η) (-p) := by
    have d : δ η= -P h := by
      dsimp only [η,P];rw [Derivation.leibniz_inv,smul_eq_mul];ring
    rw [d];exact face.curvature.neg
  have dp : Pair74 h O η 1 p (-p*(p+2)) := by
    have f : -p*(p+2)=q := by rw [hp,hq];ring
    rw [f];exact face.dp
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  obtain ⟨j1,j2,j3⟩ := widthAS co g hx de hw face.speed face.nt (s:=s) chart.redA dp face.dt
  obtain ⟨z1,z2,z3⟩ := shearCoeffs a g nz
  have s0 : 2*τ 2*τ 0=S := a.law.ext.sign
  have rs : Reduces O S (putConstant co s) := co.specialize s
  have rt : Reduces O (τ 14) t := by rw [show τ 14=_ from a.law.ext.temp];exact face.speed
  have ra : Reduces O (τ 2) (putConstant co (m.a:ℂ)) := by
    rw [show τ 2=_ from a.old.a];exact co.specialize _
  have rb : Reduces O (τ 3) (putConstant co (m.b:ℂ)) := by
    rw [show τ 3=_ from a.old.b];exact co.specialize _
  have rw0 : Reduces O (τ 1) w := by rw [show τ 1=_ from a.old.w];exact hw
  have nt := face.nt
  have st1 := rt.mul j1
  have st2 := rt.mul j2
  have st3 := rt.mul j3
  change τ 19=_ at z1
  change τ 20=_ at z2
  change τ 21=_ at z3
  rw [←z1] at st1
  rw [←z2] at st2
  rw [←z3] at st3
  constructor
  · have k := (st1.add (rt.mul ((rw0.pow 2).add (ra.mul rb)))).sub rs
    convert k using 1
    · rw [←s0]
      simp only [gap0,add_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j,
        lit_evalHW1j,Int.cast_neg,Int.cast_one,Int.cast_ofNat];ring
    · field_simp
      <;> ring
  constructor
  · have k := st2.add ((CubicI.num O 4).mul rs)
    convert k using 1
    · rw [←s0]
      simp only [gap1,add_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j,
        lit_evalHW1j,Int.cast_neg,Int.cast_one,Int.cast_ofNat];ring
    · rw [hp]
      field_simp
      <;> ring
  · have k := st3.sub ((CubicI.num O 24).mul rs)
    convert k using 1
    · rw [←s0]
      simp only [gap2,add_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j,
        lit_evalHW1j,Int.cast_neg,Int.cast_one,Int.cast_ofNat];ring
    · rw [hp]
      field_simp
      <;> ring

theorem blockSmall (c : Stage O R σ)
    (v9 : σ 9/R∈O) (v13 : σ 13^2/R∈O) : block.eval σ/R^3∈O := by
    have u := O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem (c.mem 2) 2)
      (O.pow_mem v9 2)) (O.toSubring.mul_mem v13 (c.mem 14))
    simp only [block,mul_evalHW1j,lit_evalHW1j,Int.cast_one,atom_evalHW1j,powHW1j_eval,one_mul]
    convert u using 1
    simp only [div_eq_mul_inv,←inv_pow]
    ring

theorem threeGaps (c : Stage O R σ)
    (g0 : Reduces O (gap0.eval σ) 0) (g1 : Reduces O (gap1.eval σ) 0)
    (g2 : Reduces O (gap2.eval σ) 0) (f g h : Form65) :
    Reduces O (Form65.eval σ (.add (.mul f gap0) (.add (.mul g gap1) (.mul h gap2)))) 0 := by
  have term (j : Form65) {x : K} (r : Reduces O x 0) :
      Reduces O (j.eval σ*x) 0 := by
    have p := (Reduces.self (⟨_,member131 c.mem j⟩ : O)).mul r
    simpa only [mul_zero] using p
  simp only [add_evalHW1j,mul_evalHW1j]
  simpa only [zero_add] using (term f g0).add ((term g g1).add (term h g2))

theorem corrections (co : ConstantsIn O) (c : Stage O R σ)
    (v9 : σ 9/R∈O) (v13 : σ 13^2/R∈O)
    (g0 : Reduces O (gap0.eval σ) 0) (g1 : Reduces O (gap1.eval σ) 0)
    (g2 : Reduces O (gap2.eval σ) 0) :
    Tiny134 O (R^3) (block.eval σ * adjP.eval σ) ∧
    Tiny134 O (R^3) (block.eval σ * adjH.eval σ) ∧
    Tiny134 O (R^3) (block.eval σ * adjG.eval σ) := by
  have z := blockSmall c v9 v13
  refine ⟨weighted z ?_,weighted z ?_,weighted z ?_⟩
  · exact threeGaps c g0 g1 g2 (.lit 512) (.lit 256) (.lit 0)
  · exact threeGaps c g0 g1 g2 (.lit (-3072)) (.lit 1024) (.lit 256)
  · exact threeGaps c g0 g1 g2 (.lit 3207168) (.lit 4921344) (.lit 442368)

end QSR.Integration.Ord.AxisField.Lower.OriginAS
