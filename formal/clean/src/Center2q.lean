import Real2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e w d : ResidueField O} {s : ℂ}

noncomputable def center2q (h : Ready u m) (r : Remaining) (s : ℂ) (η : K) : K :=
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let f := algebraMap ℂ K
  T*data2q (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    P T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β)

noncomputable def centers2q (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (p t w d : ResidueField O) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  let A := putConstant co s/t^2
  Reduces O (η⁻¹*(β-4*y)) (t+4*A*(p^2-4)-10*w+d*(p+2)) ∧
  Sharp2k h r O co s p t w

theorem reduce_center2q (r : Remaining) (face : FaceW2 h O co v t p c q e)
    (hw : Reduces O (W h) w) (np : p+2≠0) (selected : centers2q h r O co s p t w d) :
    let f := putConstant co
    let a := f (m.a:ℂ)
    let b := f (m.b:ℂ)
    let l := f (m.lam:ℂ)
    let j := a*(3*l-f (r.K₀:ℂ))/f s
    let L := profile2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    let A := f s/t^2
    let R := profileB2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)/t
    let Z := fixedZ2n a l d j w (f s)
    Reduces O (center2q h r s (X h)⁻¹) (t*gamma2o p A t w d j (a*b) L R Z) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨rH,X₀,Y₀,B₀,rx,ry,rb,good⟩ := selected
  let A := putConstant co s/t^2
  let j := putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have hh : B₀-4*Y₀=t+4*A*(p^2-4)-10*w+d*(p+2) := by
    refine (rH.unique ?_).symm
    convert rb.sub (four.mul ry) using 1
    ring
  have x : X₀=centerX2n p A t w d j := by
    unfold centerX2n
    linear_combination good.x/4+(p-2)*hh/4
  have y : Y₀=centerY2n p A t w d j := by
    apply mul_left_cancel₀ np
    unfold centerY2n A j
    linear_combination good.y/8+(p+1)*hh/2
  have b : B₀=centerB2n p A t w d j := by
    unfold centerB2n A j
    unfold centerY2n A j at y
    linear_combination hh+4*y
  rw [x] at rx
  rw [y] at ry
  rw [b] at rb
  have trace := data_reduces2q co m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) s
    face.curvature face.speed hw rx ry rb face.nt
  dsimp only at trace
  have eq := data_center2q (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ))
    (putConstant co (m.lam:ℂ)) (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ))
    (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) (putConstant co s) p t w d
  dsimp only at eq
  unfold A j at trace
  rw [eq] at trace
  exact face.speed.mul trace

end QSR.Integration.Ord.AxisField.Lower
