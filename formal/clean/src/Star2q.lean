import Pass2q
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

noncomputable def Cut2q (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let f := algebraMap ℂ K
  let G := (f s)^2*T^3
  let D := 4*(P+2)
  let Y := 2*(P+2)^2*(η^4 * readW0q h r PackT.rhs2o)
  let M := headOne2q (f (m.a:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β)
  let N := headTwo2q (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β)
  Tiny134 O (η^2) (G*(D+η*(η⁻¹*β))^3*(η^2*Y) - η*M - η^2*N)

theorem star2q (r : Remaining) (face : FaceW2 h O co v t p c q e)
    (hw : Reduces O (W h) w) (np : p+2≠0) (ns : putConstant co s≠0)
    (g : Tangent69 h O (X h)⁻¹) (hy : Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0)
    (hc : centers2q h r O co s p t w d) (tst : Test2o h r O co s (X h)⁻¹ p t w d)
    (cut : Cut2q h r O s) : Star2p h r O co s (X h)⁻¹ p t w d := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let f := algebraMap ℂ K
  have cb := reduce_center2q r face hw np hc
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have pu := face.curvature.add two
  have rg := ((co.specialize s).pow 2).mul (face.speed.pow 3)
  have rd := four.mul pu
  have ry := (two.mul (pu.pow 2)).mul hy
  have rv := ((eight.mul pu).mul face.speed).mul (((five.mul face.curvature).mul tst.1).add tst.2)
  obtain ⟨_,X₀,Y₀,B₀,rx,ry₀,rb,_⟩ := hc
  have bt : Reduces O (η*(η⁻¹*β)) 0 := by
    exact smulW1f g.tiny (as_member rb)
  have heads := pass_head2q (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    P T (W h) x y β η ((co.specialize s).nonzero ns) (face.speed.nonzero face.nt) g.ne
  dsimp only at heads
  have jj : f (m.a:ℂ)*(3*f (m.lam:ℂ)-f (r.K₀:ℂ))/f s =
      f ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s) := by
    rw [map_div₀,map_mul,map_sub,map_mul,map_ofNat]
  rw [jj] at heads
  exact pass2q co g.ne rg (mul_ne_zero (pow_ne_zero _ ns) (pow_ne_zero _ face.nt)) rd
    (mul_ne_zero (by norm_num) np) bt ry rv cb heads.1 heads.2 cut

end QSR.Integration.Ord.AxisField.Lower
