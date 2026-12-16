import Terms30

/-! First-order bounds for special linear combinations of derivatives of
the quadratic position. These bounds use the measured second-degree curl,
the area coefficients and the trace cancellation, without differentiating
the free third derivative of the axis. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private weight_real_xr from Bound29
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2200000

section Algebra
variable {F : Type} [Field F] [Algebra ℂ F] (d : Derivation ℂ F F)
    {k j : F} (b : Fiber d k j)

private theorem drop_three {A B C x y z : F}
    (am : A ∈ layer d k j 0) (bm : B ∈ layer d k j 0) (cm : C ∈ layer d k j 0)
    (wx : b.W 1 x) (wy : b.W 1 y) (wz : b.W 1 z)
    (sum : A*x - B*y - C*z ∈ layer d k j 1) :
    b.W 1 (A*d x - B*d y - C*d z) := by
  have eq : A*d x - B*d y - C*d z =
      d (A*x - B*y - C*z) - (x*d A - y*d B - z*d C) := by
    simp only [map_sub,Derivation.leibniz,smul_eq_mul]
    ring
  rw [eq]
  exact (b.first_weight _ sum).sub (((wx.right (deriv_layer d k j am)).sub
    (wy.right (deriv_layer d k j bm))).sub (wz.right (deriv_layer d k j cm)))

omit [Algebra ℂ F] in
private theorem volume_two (fr : Frame F Unit) (g : Lower F Unit 2)
    (zero : ∀ i, g.vol i () = 0) :
    let p := solve fr g
    p.v 0 () = -fr.k ()^2 * (2*p.u 0 ()-fr.S ()*p.u 1 ()) ∧
    p.v 1 () = -fr.k ()^2 * (p.u 1 ()-fr.S ()*2*p.u 2 ())/2 := by
  intro p
  have eq (i : Fin 2) : p.v i () =
      -(g.vol i () + area fr p.u i ()) * fr.k () / ((i.val : F)+1) := rfl
  rw [eq 0,eq 1,zero,zero]
  constructor <;> norm_num [area] <;> ring!

private noncomputable def lowerX (fr : Frame F Unit) (p : Position F Unit 2) : F :=
  2 * (fr.k () * (fr.τ () * p.u 0 () + fr.b * p.v 0 ()) -
    ((fr.BY ()).1 * p.t 0 () + (fr.BY ()).2.1 * p.u 0 () + (fr.BY ()).2.2 * p.h ())) +
  ((fr.BX ()).1 * p.t 1 () + (fr.BX ()).2.1 * p.u 1 () + (fr.BX ()).2.2 * p.v 0 ()) -
  (fr.k () * p.t 1 () - fr.τ () * p.v 0 () +
    2*fr.b*p.u 2 () - 2*fr.a*p.u 0 ()) / fr.k () -
  fr.k () * fr.S () * (fr.τ () * p.u 1 () + 2*fr.b * p.v 1 () - 2*fr.a*p.h ())

private theorem curl_two (fr : Frame F Unit) (g : Lower F Unit 2)
    (p : Position F Unit 2) (df : ∀ w, fr.D w () = d (w ()))
    (eq : curlRow fr g p 0 () = 0) :
    2*fr.k ()*d (p.h ()) - d (p.u 1 ())/fr.k () - fr.k ()*fr.S ()*d (p.v 0 ()) =
      -(g.rot 0 () + lowerX fr p) := by
  norm_num [curlRow,atY,vCoeff,spin,normal,binormal,pairing,df] at eq
  unfold lowerX
  linear_combination (norm:=ring!) eq

end Algebra

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem zero_deriv (s : m.interval) : (m.params r).D 0 s = 0 := by
  change m.D 0 s = 0
  simpa using m.D_restrict (fun _ => (0:ℝ)) s

private theorem vol_base (i : Fin 2) : (completeLayers (domainParams h r)).two.vol i () = 0 :=
  (realBridge h).vanish ((domain_data h r).second.vol i)
    (fun s => scalar_vol _ s (m.k_pos r s).ne' (zero_deriv r s) i)

private theorem rot_base : (completeLayers (domainParams h r)).two.rot 0 () ∈ L h 1 := by
  obtain ⟨x,eq,ex⟩ := (domain_data h r).second.rot 0
  obtain ⟨y,mem,ey⟩ := weight_real_xr h (Lead.par m r)
  have e : x = y := by
    apply Subtype.ext
    funext t
    change x.val t = y.val t
    rw [ex,ey,Lead.sample,(scalar_rot _ _ (zero_deriv r _)).1,Lead.value_r r h]
    rfl
  rw [← eq,e]
  exact mem

private theorem lower_weight (cf : Coeff h r) (a : Quad h r f) :
    f.W 1 (lowerX (fr h r) (q h r)) := by
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have fj : (fr h r).S () ∈ L h 1 := cf.jm
  have fk : (fr h r).k () ∈ L h 1 := cf.km
  have t (i) : f.W 1 ((q h r).t i ()) := Fiber.W.of_mem (a.t i)
  have bx := ((Fiber.W.left cf.bx.1 (t 1)).add (Fiber.W.left cf.bx.2.1 (a.u 1))).add
    (Fiber.W.left cf.bx.2.2 (a.v 0))
  have bym := ((Fiber.W.left cf.bym.1 (t 0)).add (Fiber.W.left cf.bym.2.1 (a.u 0))).add
    (Fiber.W.left cf.bym.2.2 a.pure)
  have s0 := Fiber.W.left two ((Fiber.W.left fk ((Fiber.W.left cf.tau (a.u 0)).add
    (Fiber.W.left cf.b (a.v 0)))).sub bym)
  have s1 := ((((Fiber.W.left fk (t 1)).sub (Fiber.W.left cf.tau (a.v 0))).add
    (Fiber.W.left (mul_mem two cf.b) (a.u 2))).sub
    (Fiber.W.left (mul_mem two cf.a) (a.u 0))).div fk
  have s2 := Fiber.W.left (mul_mem fk fj) (((Fiber.W.left cf.tau (a.u 1)).add
    (Fiber.W.left (mul_mem two cf.b) (a.v 1))).sub (Fiber.W.left (mul_mem two cf.a) a.pure))
  exact ((s0.add bx).sub s1).sub s2

/-- The first cancellation uses the measured R row. The remaining three
are derivatives of the contracted trace and the two volume constraints. -/
theorem rates (cf : Coeff h r) (a : Quad h r f) (rows : FieldRows h r) :
    let w := q h r
    f.W 1 (2*k h*δ (w.h ()) - δ (w.u 1 ())/k h - k h*j h*δ (w.v 0 ())) ∧
    f.W 1 (k h*δ (w.v 0 ()) - 2/k h*δ (w.u 2 ()) - 2*k h*j h*δ (w.v 1 ())) ∧
    f.W 1 (δ (w.v 0 ())+k h^2*(2*δ (w.u 0 ())-j h*δ (w.u 1 ()))) ∧
    f.W 1 (δ (w.v 1 ())+k h^2*(δ (w.u 1 ())-j h*2*δ (w.u 2 ()))/2) := by
  intro w
  have z := volume_two (fr h r) _ (vol_base h r)
  change w.v 0 () = -k h^2*(2*w.u 0 ()-j h*w.u 1 ()) ∧
    w.v 1 () = -k h^2*(w.u 1 ()-j h*2*w.u 2 ())/2 at z
  have pair := pair_mem δ (k h) (j h) (show 0 ≤ 0 by decide)
  have km : k h ∈ L h 0 := pair.1
  have jm : j h ∈ L h 0 := pair.2
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have k2 := pow_mem km 2
  refine ⟨?_,?_,?_,?_⟩
  · have first := curl_two δ (fr h r) (completeLayers (domainParams h r)).two w
      (fun _ => rfl) (rows.1 ())
    change f.W 1 (2*(fr h r).k ()*δ (w.h ()) - δ (w.u 1 ())/(fr h r).k () -
      (fr h r).k ()*(fr h r).S ()*δ (w.v 0 ()))
    rw [first]
    exact ((Fiber.W.of_mem (rot_base h r)).add (lower_weight h r f cf a)).neg
  · exact drop_three δ f km (div_mem two km) (mul_mem (mul_mem two km) jm)
      (a.v 0) (a.u 2) (a.v 1) a.trace
  · have eq (x y z : K) : x + k h^2*(2*y-j h*z) =
        1*x - (-(k h^2*2))*y - k h^2*j h*z := by ring
    rw [eq]
    apply drop_three δ f (one_mem (L h 0)) (neg_mem (mul_mem k2 two)) (mul_mem k2 jm)
      (a.v 0) (a.u 0) (a.u 1)
    change 1*w.v 0 () - (-(k h^2*2))*w.u 0 () - k h^2*j h*w.u 1 () ∈ L h 1
    rw [← eq,z.1,neg_mul,neg_add_cancel]
    exact zero_mem _
  · have eq (x y z : K) : x + k h^2*(y-j h*2*z)/2 =
        1*x - (-(k h^2/2))*y - (k h^2*j h*2/2)*z := by ring
    rw [eq]
    apply drop_three δ f (one_mem (L h 0)) (neg_mem (div_mem k2 two))
      (div_mem (mul_mem (mul_mem k2 jm) two) two) (a.v 1) (a.u 1) (a.u 2)
    change 1*w.v 1 () - (-(k h^2/2))*w.u 1 () - (k h^2*j h*2/2)*w.u 2 () ∈ L h 1
    rw [← eq,z.2,neg_mul,neg_div,neg_add_cancel]
    exact zero_mem _

end QSR.Integration.Ord.AxisField.Third
