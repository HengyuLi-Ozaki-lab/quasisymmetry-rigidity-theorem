import Base37

/-! Differentiate the two tangent trace formulas in the filtered field.
Only coefficients in layer zero are frozen during differentiation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1800000

section Algebra
variable {F : Type} [Field F] [Algebra ℂ F]
    {d : Derivation ℂ F F} {k j : F} (v : Fiber d k j)

private theorem derive_pair {G B C M Y x z x2 z2 : F}
    (hg : G ∈ layer d k j 0) (hb : B ∈ layer d k j 0) (hc : C ∈ layer d k j 0)
    (ds : v.W 1 (d v.s)) (dl : v.W 3 (d v.ell))
    (hx : v.Sym 0 (d v.x) x) (hz : v.Sym 0 (d v.y) z)
    (hxx : v.Sym 1 (d (d v.x)) x2) (hzz : v.Sym 1 (d (d v.y)) z2)
    (gy : v.W 0 (Y-G*(v.x*z-v.y*x+v.x*v.s/4)))
    (gm : v.W 0 (M-j*Y-B*(3*v.y/2-1+C)*v.s)) :
    v.W 1 (d Y-G*(v.x*z2-v.y*x2+v.s*x/4)) ∧
    v.W 1 (d M-j*d Y-3*B*v.s*z/2) := by
  have le := layers_mono d k j (show 0 ≤ 1 by decide)
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have three : (3:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 3
  have four : (4:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 4
  have d2 : d (2:F)⁻¹ = 0 := by
    simpa only [map_ofNat,map_inv₀] using d.map_algebraMap ((2:ℂ)⁻¹)
  have d3 : d 3 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (3:ℂ)
  have d4 : d (4:F)⁻¹ = 0 := by
    simpa only [map_ofNat,map_inv₀] using d.map_algebraMap ((4:ℂ)⁻¹)
  have s : v.Sym 0 v.s v.s := Fiber.Sym.refl Fiber.W.rad
  have J := ((Fiber.Sym.left v.xy_mem.1 hz).sub
    (Fiber.Sym.left v.xy_mem.2 hx)).add ((Fiber.Sym.left v.xy_mem.1 s).div four)
  have low := ((Fiber.Sym.left (le hg) J).test Y).mpr gy
  have wy := (v.shift_lower (low.up (show 0 ≤ 1 by decide))).mpr (Fiber.W.left (le hg) J.bound)
  constructor
  · have term := ((Fiber.Sym.left v.xy_mem.1 hzz).sub (Fiber.Sym.left v.xy_mem.2 hxx)).add
      ((s.mul hx).div four)
    apply ((Fiber.Sym.left (le hg) term).test _).mp
    have all := ((low.rate ds dl).add (J.bound.right (deriv_layer d k j hg))).add
      (Fiber.W.left (le hg) ((Fiber.W.left v.xy_mem.1 ds).div four))
    refine (show d Y-G*(v.x*d (d v.y)-v.y*d (d v.x)+v.s*d v.x/4) = _ from ?_).symm ▸ all
    simp only [map_add,map_sub,div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,d4]
    ring
  · have dj : d j ∈ layer d k j 1 := (pair_mem d k j (le_refl 1)).2
    have a := add_mem (sub_mem (div_mem (mul_mem three v.xy_mem.2) two)
      (one_mem (layer d k j 1))) (le hc)
    have rest := ((((gm.rate ds dl).add (Fiber.W.left dj wy)).add
      (Fiber.W.left (mul_mem (le hb) a) ds)).add
      (Fiber.W.left (mul_mem a (deriv_layer d k j hb)) Fiber.W.rad)).add
      (Fiber.W.left (mul_mem (le hb) (deriv_layer d k j hc)) Fiber.W.rad)
    have main := (((Fiber.Sym.left (mul_mem three (le hb)) s).mul hz).div two)
    apply (main.test _).mp
    refine (show d M-j*d Y-3*B*v.s*d v.y/2 = _ from ?_).symm ▸ rest
    simp only [map_add,map_sub,div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,
      d2,d3,Derivation.map_one_eq_zero]
    ring
end Algebra

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem derive_traces (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (gy : f.W 0 (GY h r-areaScale h r*(f.x*Ylead h r 1-f.y*Xlead h r 1+f.x*f.s/4)))
    (gm : f.W 0 (GM h r-j h*GY h r-dotScale h r*(3*f.y/2-1+(k h)^2*
      (domainParams h r).lam/(fr h r).a)*f.s)) :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 1 (δ (GY h r)-areaScale h r*(f.x*Z 2-f.y*X 2+f.s*X 1/4)) ∧
    f.W 1 (δ (GM h r)-j h*δ (GY h r)-3*dotScale h r*f.s*Z 1/2) := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have lm : (domainParams h r).lam ∈ L h 0 := (L h 0).algebraMap_mem (m.lam:ℂ)
  have am : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  obtain ⟨hg,_,hb,_⟩ := scales h r
  exact derive_pair f hg hb (div_mem (mul_mem (pow_mem km 2) lm) am) ds dl
    (hx 0) (hy 0) (hx 1) (hy 1) gy gm

end QSR.Integration.Ord.AxisField.Third
