import Transport2x
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

def amp (h : Ready u m) (s : ℂ) := (X h)⁻¹*z2g h s/algebraMap ℂ K s
def centre (h : Ready u m) (s : ℂ) :=
  (X h)⁻¹^2*δ (X h)+(z2g h s)⁻¹*(X h)⁻¹*δ (z2g h s)
def shift (h : Ready u m) (s : ℂ) :=
  algebraMap ℂ K s*((X h)⁻¹*k h^2)*(z2g h s)⁻¹ - 4*centre h s

theorem coordinates (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) :
    Reduces O (amp h s) 0 ∧ amp h s ≠ 0 ∧ Reduces O (shift h s) 0 ∧ n+1≠0 ∧
    Pair74 h O (X h)⁻¹ 1 w 0 ∧ Pair74 h O (X h)⁻¹ 1 t (4*t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨bn,_,np⟩ := in_family g data hp hq
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have nz := (co.specialize s).nonzero ns
  have hx : (X h)⁻¹*X h=1 := inv_mul_cancel₀ (fun h0=>g.ne (by rw [h0,inv_zero]))
  refine ⟨?_,div_ne_zero (mul_ne_zero g.ne data.nonzero) nz,?_,np,?_,?_⟩
  · simpa only [zero_div] using data.small.div (co.specialize s) ns
  · simpa only [bn,sub_self] using data.factor.sub (four.mul data.rate)
  · have nb : b≠0 := by rw [bn];exact mul_ne_zero (by norm_num) hn
    have iz : z2g h s∈O := Classical.byContradiction (fun bad => nb (pole.mp bad))
    have ms := (jet2g g st hw hu face dq s data.sign).zmem
    have u := (prepare2j r co g hx (as_member hw) face.speed face.nt data.sq ms iz).1
    have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact ⟨_,lo (first_coords h).2.1,by rw [one_mul];exact hw,
      by rw [one_mul];exact smulW1f g.tiny u⟩
  · convert face.dt using 1
    rw [hp]
    ring

end QSR.Integration.Ord.AxisField.Lower.First2x
