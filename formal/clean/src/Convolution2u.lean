import Tables2u
import Net2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

theorem reconstruct {ν : ℕ → K} (v : Env2v O ν) :
    ∃ qr qd qh : K, Mod O (table ν)
      (inside (table ν 4) (N ν 4 dU0) (N ν 5 dU1) (N ν 5 h2s) (N ν 9 f2s) qr qd qh)
      residue := by
  have e := env v
  obtain ⟨r,d,h,f⟩ := tables v
  obtain ⟨qr,g⟩ := verifyR e r
  obtain ⟨qd,j⟩ := verifyD e d
  obtain ⟨qh,k⟩ := verifyH e h
  let σ := table ν
  have a := (lift e ((Correct.lit σ 256).mul ((Correct.atom σ 4).power 5))).mul f e
  have b := (lift e (Correct.lit σ 144)).mul g e
  have c := (lift e (Correct.lit σ 72)).mul j e
  have eq := a.plus (b.plus (c.plus k)).neg
  rw [Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat] at eq
  refine ⟨qr,qd,qh,?_⟩
  rw [←merge]
  exact eq

theorem final_step (e : Env O σ) (z : σ 4 ≠ 0) (iz : (σ 4)⁻¹ ∈ O)
    (nr nd nh nf qr qd qh f3 f4 f5 B : K)
    (H : B = σ 4^8 * (σ 3^3*f3 + σ 3^4*f4 + σ 3^5*f5)) (p : Data)
    (P : Correct σ B p)
    (rest : Mod O σ (inside (σ 4) nr nd nh nf qr qd qh) residue)
    (check : zeroCheck (squash ((outsideD.mul residue).plus (scalingD.mul p).neg)) = true) :
    ∃ q₁ q₂ q₃ y : K, y ∈ O ∧
      weighted2t (σ 3) (σ 11) ((2*σ 2)^2*σ 0^3) (2*σ 2*σ 0/σ 4) (σ 1*σ 2)
        (σ 0) nr nd nh nf q₁ q₂ q₃ f3 f4 f5 = σ 3^6*y := by
  have lhs := (lift e (outside_spec σ)).mul rest e
  have rhs := lift e ((scaling_spec σ).mul P)
  have g := ((lhs.plus rhs.neg).squash e).finish e check
  rw [H] at g
  exact ⟨_,_,_,cancel e z iz nr nd nh nf qr qd qh f3 f4 f5 g⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

