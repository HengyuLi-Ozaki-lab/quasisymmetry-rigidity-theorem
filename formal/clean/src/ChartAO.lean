import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ} {z x y Z Z₀ : K}
theorem chart (hz : z∈O)
    (hx : Near O η x (-2)) (hy : Near O η y 0) (dy : Near O η (η*δ y) 0)
    (sz : Near O η (η*δ z) (z*(2-z)))
    (ddz : Near O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))))
    (rz : Near O η Z Z₀) :
    Near O η (y+2*x^2) 8 ∧
    Near O η (η*δ y+7*x*y+6*x^3) (-48) ∧
    Near O η (Z*(z-x)) (Z₀*(z+2)) ∧
    Near O η (Z*(η*δ z-y+z*(z-x))) (4*z*Z₀) ∧
    Near O η (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) 0 := by
  have u := Near.same η hz
  have k := Near.nat O η
  have m := (sz.sub hy).add (u.mul (u.sub hx))
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert hy.add ((k 2).mul (hx.pow 2)) using 1 <;> push_cast <;> ring
  · convert (dy.add (((k 7).mul hx).mul hy)).add ((k 6).mul (hx.pow 3)) using 1 <;> push_cast <;> ring
  · convert rz.mul (u.sub hx) using 1 <;> ring
  · convert rz.mul m using 1 <;> ring
  · convert rz.mul ((((ddz.sub dy).add (sz.mul (u.sub hx))).add
      (u.mul (sz.sub hy))).add ((hx.add u).mul m)) using 1 <;> ring

theorem remove {k z z₀ a m f : K} {u v m₀ : ResidueField O}
    (g : Tangent69 h O η) (hk : Reduces O k u) (hz : Near O η z z₀) (zr : Reduces O z v)
    (hm : Reduces O m m₀) (nu : u≠0) (nv : v≠0)
    (st : (k*z*a+η*f)/η^2∈O) (hf : Near O η f (-(k*z₀*m))) :
    Near O η (a/η) m := by
  have a₀ := (hk.mul zr).inv (mul_ne_zero nu nv)
  have r := O.toSubring.sub_mem (O.toSubring.sub_mem st hf.err)
    (O.toSubring.mul_mem (as_member (hk.mul hm)) hz.err)
  apply Near.ofErr g (as_member hm)
  convert O.toSubring.mul_mem (as_member a₀) r using 1
  have nk := hk.nonzero nu
  have nz := zr.nonzero nv
  have ne := g.ne
  rw [←div_eq_inv_mul,eq_comm,div_eq_iff (mul_ne_zero nk nz),add_div (k*z*a),sq η,←div_div (η*f),mul_div_cancel_left₀ _ ne]
  ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
