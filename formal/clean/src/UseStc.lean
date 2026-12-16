import PushStc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong
variable {e : K} {σ : ℕ → K}

theorem inside (h : Ready u m) (z : ℝ) : realInclusion z∈intrinsic h :=
  (intrinsic h).algebraMap_mem (z:ℂ)

theorem real (co : ConstantsIn O) (z : ℝ) :
    Reduces O (realInclusion z) (((putConstant co).comp Complex.ofRealHom) z) :=
  co.specialize (z:ℂ)

theorem core_project {p0 p1 p2 q0 q1 q2 : ℝ} {w t : K}
    {i j : ResidueField O} (co : ConstantsIn O) (rw : Reduces O w i) (rt : Reduces O t j) :
    let p := realInclusion
    let φ := (putConstant co).comp Complex.ofRealHom
    Reduces O (coreW (p p0) (p p1) (p p2) (p q0) (p q1) (p q2) w t)
      (coreW (φ p0) (φ p1) (φ p2) (φ q0) (φ q1) (φ q2) i j) := by
  have r := real co
  have n : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  exact ((r p1).add ((n.mul (r p2)).mul rw)).add (rt.mul ((r q1).add ((n.mul (r q2)).mul rw)))

theorem use_projection (b : At h O w) {z : K} {v : ResidueField O}
    (p0 p1 p2 q0 q1 q2 : ℝ) (rt : Reduces O (torque h) t) (rz : Reduces O z v)
    (eq : let p := realInclusion
          let e := (X h)⁻¹
          let M := core (p p0) (p p1) (p p2) (p q0) (p q1) (p q2) (W h) (torque h)
          Reduces O (X h*express (p m.a) (p m.lam) (torque h) (bend h) (dx2 h e) (dx3 h e)
            (δ (torque h)/e) (δ (δ (torque h))) (e*δ (δ (δ (torque h)))) M+z) 0) :
    let φ := (putConstant b.mv.co).comp Complex.ofRealHom
    coreW (φ p0) (φ p1) (φ p2) (φ q0) (φ q1) (φ q2) w t*(-(φ m.a*φ m.b)-w^2)-v=0 := by
  let co := b.mv.co
  let p := realInclusion
  let e := (X h)⁻¹
  let M := core (p p0) (p p1) (p p2) (p q0) (p q1) (p q2) (W h) (torque h)
  let F := δ (torque h)/e
  let G := primitive (p m.a) (p m.lam) (torque h) (bend h) (corr h)
    (dx2 h e) F (δ (δ (torque h))) M
  let Z := corr h*G+correction (p m.a) (p m.lam) (W h) (torque h)
    (p q0) (p q1) (p q2) (bend h) (corr h) (dx2 h e) F
  have inG : X h*G∈intrinsic h := by
    have h1 : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    have k0 : k h∈intrinsic h := (intrinsic_jets h 0).1
    have jt : torque h∈intrinsic h := torsion_mem h
    have iw : W h∈intrinsic h := h1 (first_coords h).2.1
    have jx := x_mem h
    unfold G primitive F M core p bend corr dx2 e
    repeat' first | assumption | apply inside | apply m₂ | apply intrinsic_stable h |
      apply pow_mem | apply inv_mem | apply div_mem | apply mul_mem | apply add_mem | apply sub_mem | apply neg_mem
  have iz : Z∈O := by
    obtain ⟨c,rc,rb⟩ := Strong0aa.leading b.mv b.gn
    have ic := as_member rc
    have im := as_member rb
    have id : dx2 h e∈O := as_member (jets b.mv rc).1
    have it := b.iv
    have iw := b.mv.iw
    have ij : F∈O := torque_fit b.mv b.cv b.gn
    obtain ⟨f,rf⟩ := datum ij
    have ii := as_member (torque_jets b.mv rf).1
    unfold Z correction G primitive M core p
    repeat' first | assumption | apply regular co | apply numeral co | apply prod | apply sum | apply pwr | apply minus | apply dif
  have nx : X h≠0 := fun a => b.mv.ne (by rw [a,inv_zero])
  have dt := transport h nx p0 p1 p2 q0 q1 q2
  have r := (core_project (p0:=p0) (p1:=p1) (p2:=p2) (q0:=q0) (q1:=q1) (q2:=q2)
    co b.rw rt).mul (wt (g:=b.mv) b.rw b.iv)
  have out := (eq.add (r.sub rz)).add (smulW1f b.mv.te iz)
  rw [add_zero,zero_add] at out
  apply clean b.mv.toClockW0j inG
  convert out using 1
  dsimp only at dt eq
  unfold Z G F M p e
  linear_combination dt

end QSR.Integration.Ord.AxisField.Lower.Delay
