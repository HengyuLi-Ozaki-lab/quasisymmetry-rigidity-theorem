import DiskMinor

/-! The time shift is solved in actual smooth germs.  The inverse of the
Euler derivative on orders two to four is a quadratic in that derivative. -/
noncomputable section
namespace QSR.Integration.Phase
open QSR.Projection QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Filter
open scoped ContDiff Topology
open private term_mul from Profiles

abbrev Scalar := Plane → ℝ

def E (f : Scalar) : Scalar :=
  (fun z => z.1)*partialD (1,0) f + (fun z => z.2)*partialD (0,1) f

theorem es {f : Scalar} (h : smooth f) : smooth (E f) :=
  (smooth_X.prod (h.D _)).plus (smooth_Y.prod (h.D _))

theorem ec {f : Scalar} (h : smooth f) (n i : ℕ) :
    coeff (E f) n i = n * coeff f n i := by
  let A : Triple := fun z => (f z,0,0)
  have ha : smoothVec A := ⟨h,smooth_const 0,smooth_const 0⟩
  exact congrArg Prod.fst (congrFun (congrFun (vec_radial ha) n) i)

def scaleF (c : ℝ) (f : Scalar) : Scalar := fun z => c*f z

theorem ss {f : Scalar} (h : smooth f) (c : ℝ) : smooth (scaleF c f) :=
  (smooth_const c).prod h

theorem sc {f : Scalar} (h : smooth f) (c : ℝ) :
    coeff (scaleF c f) = fun n i => c * coeff f n i := Taylor.const_mul h c

def inverse (f : Scalar) :=
  scaleF (26/24) f + scaleF (-9/24) (E f) + scaleF (1/24) (E (E f))

theorem inv_smooth {f : Scalar} (h : smooth f) : smooth (inverse f) :=
  ((ss h _).plus (ss (es h) _)).plus (ss (es (es h)) _)

theorem inv_coeff {f : Scalar} (h : smooth f) (n i : ℕ) :
    coeff (inverse f) n i = ((n:ℝ)^2-9*(n:ℝ)+26)/24 * coeff f n i := by
  unfold inverse
  rw [Taylor.add ((ss h _).plus (ss (es h) _)) (ss (es (es h)) _),
    Taylor.add (ss h _) (ss (es h) _),sc h,sc (es h),sc (es (es h))]
  simp only [Pi.add_apply,ec h,ec (es h)]
  ring

theorem zero_coeff : coeff (0:Scalar) = 0 := by
  rw [show (0:Scalar) = (fun _ => 0) from rfl,Taylor.constant]
  ext n i
  simp [term]

theorem invert {f : Scalar} (h : smooth f) (h0 : Agree 1 (coeff f) 0) :
    Agree 4 (coeff (E (inverse f))) (coeff f) := by
  intro n hn i
  rw [ec (inv_smooth h),inv_coeff h]
  by_cases lo : n ≤ 1
  · simp [h0 n lo i]
  have hl : 2 ≤ n := by omega
  interval_cases n <;> norm_num <;> ring

theorem realize (K : ℝ) (w : Series ℝ) :
    ∃ t : Scalar, smooth t ∧ coeff t = Moving.radialCurl K w := by
  let X : Scalar := fun z => z.1
  let Y : Scalar := fun z => z.2
  let V := X*X*Y
  let W := X*Y*Y
  have sx : smooth X := smooth_X
  have sy : smooth Y := smooth_Y
  have sv : smooth V := (sx.prod sx).prod sy
  have sw : smooth W := (sx.prod sy).prod sy
  have cx : coeff X = term 1 0 1 := Taylor.X
  have cy : coeff Y = term 1 1 1 := Taylor.Y
  have cv : coeff V = term 3 1 1 := by
    unfold V
    rw [Taylor.mul (sx.prod sx) sy,Taylor.mul sx sx,cx,cy,term_mul,term_mul,one_mul,one_mul]
  have cw : coeff W = term 3 2 1 := by
    unfold W
    rw [Taylor.mul (sx.prod sy) sy,Taylor.mul sx sy,cx,cy,term_mul,term_mul,one_mul,one_mul]
  refine ⟨scaleF (K/2) V + scaleF (w 2 0/3) (V*X) + scaleF (w 2 1/2) (V*Y) +
    scaleF (w 2 2) (W*Y), (((ss sv _).plus (ss (sv.prod sx) _)).plus
      (ss (sv.prod sy) _)).plus (ss (sw.prod sy) _),?_⟩
  rw [Taylor.add (((ss sv _).plus (ss (sv.prod sx) _)).plus (ss (sv.prod sy) _))
    (ss (sw.prod sy) _), Taylor.add ((ss sv _).plus (ss (sv.prod sx) _)) (ss (sv.prod sy) _),
    Taylor.add (ss sv _) (ss (sv.prod sx) _),sc sv,sc (sv.prod sx),sc (sv.prod sy),
    sc (sw.prod sy),Taylor.mul sv sx,Taylor.mul sv sy,Taylor.mul sw sy,cv,cw,cx,cy,
    term_mul,term_mul,term_mul]
  funext n i
  by_cases n3 : n=3
  · subst n; norm_num [Moving.radialCurl,term]
  by_cases n4 : n=4
  · subst n
    by_cases ii : i≤3
    · interval_cases i <;> norm_num [Moving.radialCurl,term]
    · simp [Moving.radialCurl,term,ii,show i ≠ 1 by omega,show i ≠ 2 by omega,
        show i ≠ 3 by omega]
  norm_num [Moving.radialCurl,term,n3,n4]

theorem divide {a b : Scalar} (ha : smooth a) (hb : smooth b) (nb : b 0 ≠ 0)
    {d : ℕ} (low : Agree d (coeff a) 0) :
    smooth (a*b⁻¹) ∧ Agree d (coeff (a*b⁻¹)) 0 := by
  have bi : smooth b⁻¹ := by
    filter_upwards [hb,hb.self_of_nhds.continuousAt.eventually_ne nb] with z hs nz
    exact hs.inv nz
  refine ⟨ha.prod bi,?_⟩
  have zero : smooth (0:Scalar) := smooth_const 0
  have eq := Agree.product (· * ·) low (Agree.refl d (coeff b⁻¹))
  rw [Taylor.mul ha bi]
  rw [←zero_coeff,←Taylor.mul zero bi,zero_mul,zero_coeff] at eq
  exact eq

theorem solve (K : ℝ) (v C : Scalar) (sv : smooth v) (sc : smooth C)
    (unit : C 0 ≠ 0) (van : Agree 1 (coeff v) 0)
    (w : Scalar → Series ℝ)
    (lag : ∀ f g, smooth f → smooth g → Agree 1 (coeff f) 0 → Agree 1 (coeff g) 0 →
      Agree 2 (coeff f) (coeff g) → Agree 2 (w f) (w g)) :
    ∃ f : Scalar, smooth f ∧ Agree 1 (coeff f) 0 ∧
      Agree 4 (coeff (v + C * E f)) (Moving.radialCurl K (w f)) := by
  have sn := ss sv (-1)
  have vn : Agree 1 (coeff (scaleF (-1) v)) 0 := by
    intro n hn i
    simp [Phase.sc sv,van n hn i]
  let a := scaleF (-1) v * C⁻¹
  obtain ⟨sa,va⟩ := divide sn sc unit vn
  have hsa : smooth a := sa
  have hme : ∀ z, a z = -v z * (C z)⁻¹ := by
    intro z
    simp [a,scaleF]
  let g := inverse a
  have sg : smooth g := inv_smooth sa
  have vg : Agree 1 (coeff g) 0 := by
    intro n hn i
    rw [inv_coeff hsa,va n hn i]
    simp
  obtain ⟨t,st,ct⟩ := realize K (w g)
  have vt : Agree 2 (coeff t) 0 := by
    intro n hn i
    rw [ct]
    simp [Moving.radialCurl,show n ≠ 3 by omega,show n ≠ 4 by omega]
  obtain ⟨sb,vb⟩ := divide st sc unit vt
  let b := t*C⁻¹
  have hsb : smooth b := sb
  let f := inverse (a+b)
  have sf : smooth f := inv_smooth (sa.plus sb)
  have low : Agree 2 (coeff f) (coeff g) := by
    intro n hn i
    rw [inv_coeff (hsa.plus hsb),inv_coeff hsa,Taylor.add hsa hsb]
    simp [b,vb n hn i]
  have vf := (low.lower (show 1 ≤ 2 by decide)).trans vg
  have same := lag f g sf sg vf vg low
  have tgt : Moving.radialCurl K (w f) = coeff t := by
    rw [ct]
    funext n i
    simp only [Moving.radialCurl,same 2 le_rfl (i-1)]
  refine ⟨f,sf,vf,?_⟩
  have vab : Agree 1 (coeff (a+b)) 0 := by
    intro n hn i
    rw [Taylor.add hsa hsb]
    simp [a,b,va n hn i,vb n (by omega) i]
  have solveE : Agree 4 (coeff (E f)) (coeff (a+b)) := invert (hsa.plus hsb) vab
  have mult := Agree.product (· * ·) (Agree.refl 4 (coeff C)) solveE
  have trueEq : (v + C * (a+b)) =ᶠ[𝓝 0] t := by
    filter_upwards [sc.self_of_nhds.continuousAt.eventually_ne unit] with z hz
    simp only [Pi.add_apply,Pi.mul_apply,hme,b,Pi.inv_apply]
    field_simp [hz]
    ring
  rw [tgt,←Taylor.congr trueEq,Taylor.add sv (sc.prod (es sf)),
    Taylor.add sv (sc.prod (hsa.plus hsb)), Taylor.mul sc (es sf),
    Taylor.mul sc (hsa.plus hsb)]
  intro n hn i
  simp only [Pi.add_apply,mult n hn i]

end QSR.Integration.Phase
