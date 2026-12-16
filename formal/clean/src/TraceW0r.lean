import ProfileW0r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EndW0r


def mass (h : Ready u m) := k h^2 * W h
def traceTerm (h : Ready u m) := mass h ^ 2 / δ (mass h)

private theorem quotient (z c w j : K) (hz : z=c*w^2/j) :
    δ z=(δ c*w^2+c*(δ w*w+w*δ w)-z*δ j)/j := by
  rw [hz]
  simp only [div_eq_mul_inv,pow_two,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
  ring

private theorem remove (y G H z w R : K) (ne : e≠0) (ng : G≠0)
    (dy : y/δ y=e*w/G) (hz : z=e*H)
    (dj : G=2*w+e*δ w) (de : δ e= -1-R) :
    H-2*y*δ H/δ y=z/G*(δ w-2*w*(R/e))-2*w/G*δ z := by
  have dz : δ z=δ e*H+e*δ H := by
    rw [hz,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [show 2*y*δ H/δ y=2*(y/δ y)*δ H by ring,dy,dz,hz,de]
  field_simp
  rw [dj]
  ring

theorem compute (g : MovingW0j h O e 1) {w : ResidueField O}
    (hw : Reduces O (W h) w) (nw : w ≠ 0)
    (rc : Reduces O (e^2*k h^2) (-4)) (dc : Reduces O (δ (e^2*k h^2)) 0)
    (dr : Reduces O (corrN1q h e/e) 0)
    (dw : Reduces O (δ (W h)) (w^2)) (ddw : Reduces O (e*δ (δ (W h))) 0) :
    mass h∉O ∧ δ (mass h) ≠ 0 ∧ Reduces O (e*traceTerm h) (-2*w) ∧
      Reduces O (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)) (2*w^2) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  let G := 2*W h+e*δ (W h)
  let C := e^2*k h^2
  let z := C*W h^2/G
  have rm : mass h∉O := by
    intro hm
    have r0 := smulW1f (by simpa using g.te.pow 2 : Reduces O (e^2) 0) hm
    rw [mass,←mul_assoc] at r0
    exact mul_ne_zero (by norm_num) nw ((rc.mul hw).unique r0)
  have rg : Reduces O G (2*w) := by
    simpa only [add_zero] using (two.mul hw).add g.dw
  have n2 : 2*w≠0 := mul_ne_zero (by norm_num) nw
  have ng : G ≠ 0 := by
    intro eg
    rw [eg] at rg
    exact n2 (rg.unique (Reduces.zero O))
  have ne := g.ne
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : e*δ (k h)=k h := by
    have a := g.one
    rw [X,←mul_div_assoc] at a
    exact (div_eq_one_iff_eq (inc_ne (curvature_nonzero h))).mp a
  have dy : δ (mass h)=k h^2*G/e := by
    apply (eq_div_iff ne).mpr
    simp only [mass,G,pow_two,Derivation.leibniz,smul_eq_mul]
    linear_combination 2*W h*k h*dk
  have ny : δ (mass h) ≠ 0 := by
    rw [dy]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ nk) ng) ne
  have ry : mass h/δ (mass h)=e*W h/G := by
    rw [dy,mass]
    field_simp [nk,ng,ne] <;> ring
  have hz : z=e*traceTerm h := by
    rw [traceTerm,dy,mass]
    dsimp only [z,C]
    field_simp [nk,ng,ne] <;> ring
  have rz : Reduces O z (-2*w) := by
    convert (rc.mul (hw.pow 2)).div rg n2 using 1
    field_simp
    <;> ring
  have d2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have dg : Reduces O (δ G) (w^2) := by
    have d : δ G=(2+δ e)*δ (W h)+e*δ (δ (W h)) := by
      simp only [G,Derivation.leibniz,map_add,smul_eq_mul,d2]
      ring
    rw [d]
    convert ((two.add g.de).mul dw).add ddw using 1
    ring
  have dz : Reduces O (δ z) (-3*w^2) := by
    rw [quotient z C (W h) G rfl]
    convert (((dc.mul (hw.pow 2)).add (rc.mul ((dw.mul hw).add (hw.mul dw)))).sub
      (rz.mul dg)).div rg n2 using 1
    field_simp
    <;> ring
  refine ⟨rm,ny,hz ▸ rz,?_⟩
  have de : δ e= -1-corrN1q h e := by
    rw [corrN1q,eq_inv_of_mul_eq_one_left g.one,Derivation.leibniz_inv,smul_eq_mul]
    ring
  rw [remove (mass h) G (traceTerm h) z (W h) (corrN1q h e) ne ng ry hz rfl de]
  convert ((rz.div rg n2).mul (dw.sub ((two.mul hw).mul dr))).sub
    (((two.mul hw).div rg n2).mul dz) using 1
  field_simp
  <;> ring


end EndW0r
end QSR.Integration.Ord.AxisField.Lower
