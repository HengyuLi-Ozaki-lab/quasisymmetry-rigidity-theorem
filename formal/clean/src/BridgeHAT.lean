import CheckHAT
import SupportAT
import WeightHAT
import PolysAT
import GapHAT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem rawH_eval (r : Remaining) :
    read55 h r rawH = lowH (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion r.n₂) := by
  obtain ⟨cx,cy⟩ := read2g h r
  obtain ⟨_,_,ww,_⟩ := readS74 h r
  rw [← cx,← cy,← ww]
  rfl

theorem readH (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) :
    Tiny134 O (η^4) ((η*k h^2)*(η^6*unscaledH2l (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h))))) +
      η^4*(η^3*lowH (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion r.n₂))) := by
  have pp := small2g h r co st g hw hu ht 3 4 remH checkH
  change Reduces O (η^3*(k h^2*(6*k h^2 * read55 h r HP74 - read55 h r rawH2l)-read55 h r rawH)) 0 at pp
  have van := vanish74 h r rows
  rw [van,mul_zero,zero_sub,mul_neg,sub_eq_add_neg,← neg_add, mul_neg] at pp
  have d := pp.neg
  rw [neg_neg,neg_zero,readH2l,rawH_eval] at d
  exact lift 3 g.ne d

theorem lowH_eval (σ : ℕ → K) :
    rawTreeH.raw.eval σ = lowH (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0Form2j.eval σ) (x1Form2j.eval σ) (x2Form2j.eval σ) (x3Form2j.eval σ) (v0Form2j.eval σ) (v1Form2j.eval σ) (v2Form2j.eval σ) (v3Form2j.eval σ) (σ 22) (σ 23) (σ 24) (σ 25) (σ 26) (σ 27) (σ 28) (σ 29) :=
  Tree2l.sound σ rawTreeH

theorem fourthH_eval (σ : ℕ → K) :
    fourthTreeH.raw.eval σ = fourthH (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21) (σ 22) (σ 23) (σ 24) (σ 25) (σ 26) (σ 27) (σ 28) (σ 29) :=
  Tree2l.sound σ fourthTreeH

theorem bridgeH (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ) :
    Tiny134 O (η^3) (σ 14*(2*(firstH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18))+η^2*thirdH2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21)) + η^3*fourthH (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion r.n₂)) := by
  let ρ := scatter h r σ
  have eq := readH r rows co st g hw hu ht
  rw [weightH2l,weightH] at eq
  have c := scattered r co hσ
  have a := c.sound diffH_checked
  rw [pow_zero,mul_one,diffH,add_evalHW1j,mul_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,powHW1j_eval,atom_evalHW1j,subHW1j_eval] at a
  change Tiny134 O (σ 9^4) (σ 14*gapH2l.eval ρ +
    σ 9^4*(rawTreeH.raw.eval ρ-fourthTreeH.raw.eval ρ)) at a
  rw [hσ.at9,gapH2l,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,
    add_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,add_evalHW1j,
    mul_evalHW1j,atom_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j] at a
  have v9 : ρ 9 = η := hσ.at9
  rw [v9] at a
  have q := peel g.ne (q:=scaledFormH2l.eval ρ) (a:=rawTreeH.raw.eval ρ) (O:=O) (by
    rw [scaledFormH2l_eval,lowH_eval]
    change Tiny134 O (η^4) (σ 14*(scaledH2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0Form2j.eval σ) (x1Form2j.eval σ) (x2Form2j.eval σ) (x3Form2j.eval σ) (v0Form2j.eval σ) (v1Form2j.eval σ) (v2Form2j.eval σ) (v3Form2j.eval σ) (σ 9)) +
      η^4*lowH (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0Form2j.eval σ) (x1Form2j.eval σ) (x2Form2j.eval σ) (x3Form2j.eval σ) (v0Form2j.eval σ) (v1Form2j.eval σ) (v2Form2j.eval σ) (v3Form2j.eval σ) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion r.n₂))
    rw [hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
      hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
    exact eq) a
  rw [firstFormH2j_eval,forceFormH2j_eval,thirdFormH2l_eval,fourthH_eval] at q
  exact q

theorem residueH (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ)
    {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ f₀ j₀ s₀ z₀ z1₀ z2₀ z3₀ w1₀ w2₀ w3₀ : ResidueField O}
    (ρa : Reduces O (σ 2) a₀)
    (ρb : Reduces O (σ 3) b₀)
    (ρlam : Reduces O (σ 4) lam₀)
    (ρw : Reduces O (σ 1) w₀)
    (ρt : Reduces O (σ 14) t₀)
    (ρr5 : Reduces O (σ 5) r5₀)
    (ρr6 : Reduces O (σ 6) r6₀)
    (ρr7 : Reduces O (σ 7) r7₀)
    (ρr8 : Reduces O (σ 8) r8₀)
    (ρp : Reduces O (σ 10) p₀)
    (ρf : Reduces O (σ 11) f₀)
    (ρj : Reduces O (σ 12) j₀)
    (ρs : Reduces O (signForm2j.eval σ) s₀)
    (ρz : Reduces O (σ 15) z₀)
    (ρz1 : Reduces O (σ 16) z1₀)
    (ρz2 : Reduces O (σ 17) z2₀)
    (ρz3 : Reduces O (σ 18) z3₀)
    (ρw1 : Reduces O (σ 19) w1₀)
    (ρw2 : Reduces O (σ 20) w2₀)
    (ρw3 : Reduces O (σ 21) w3₀)
    (nt : t₀≠0) :
    Reduces O ((2*(firstH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18))+η^2*thirdH2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21))/η^3)
      (-fourthH a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ f₀ j₀ s₀ z₀ z1₀ z2₀ z3₀ w1₀ w2₀ w3₀ (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 1:ℂ)) (putConstant co (r.m₂ 2:ℂ)) (putConstant co (r.f₃ 0:ℂ)) (putConstant co (r.f₃ 1:ℂ)) (putConstant co (r.f₃ 2:ℂ)) (putConstant co (r.f₃ 3:ℂ)) (putConstant co (r.n₂:ℂ))/t₀) :=
  solve g.ne nt ρt (moveH ρa ρb ρlam ρw ρt ρr5 ρr6 ρr7 ρr8 ρp ρf ρj ρs ρz ρz1 ρz2 ρz3 ρw1 ρw2 ρw3
    (co.specialize (r.m₂ 0:ℂ)) (co.specialize (r.m₂ 1:ℂ)) (co.specialize (r.m₂ 2:ℂ)) (co.specialize (r.f₃ 0:ℂ)) (co.specialize (r.f₃ 1:ℂ)) (co.specialize (r.f₃ 2:ℂ)) (co.specialize (r.f₃ 3:ℂ)) (co.specialize (r.n₂:ℂ))) (bridgeH r rows co st g hw hu ht hσ)

end QSR.Integration.Ord.AxisField.Lower.FourthAT
