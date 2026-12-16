import QSR.Release2.a3_divergence.divergence_ops
import QSR.Release2.a3_product.factor_composition

/-! Physical exponential conjugation and the first-order correction that
relates the divergence operator to its nondivergence principal part. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.ProductPhase Set MeasureTheory
open scoped Topology
open private smooth_mul_rule from QSR.Release2.front_coupling.physical_weight
open private D_off from QSR.Release2.front_coupling.phase_energy
set_option maxHeartbeats 2400000

private theorem dtotal (i : Fin 3) (F : Fin 3→Smooth) :
    D i (total F)=total fun j => D i (F j) := by
  apply Smooth.mk.injEq .. |>.mpr
  funext x
  change D i (total F) x=total (fun j => D i (F j)) x
  simp only [total,D_add,add_val]

theorem conjugation (A : MatrixField) (ha : Symmetric A) (t : ℝ) (p f : Smooth) (x : V) :
    let w := expScale t p*f
    evenPart A t p w x+oddPart A t p w x=expScale t p x*DA A f x := by
  dsimp only
  have de (i j : Fin 3) : D i (D j (expScale t p*f)) x=
      expScale t p x*(D i (D j f) x+t*D j p x*D i f x+t*D i p x*D j f x+
        (t^2*D i p x*D j p x+t*D i (D j p) x)*f x) := by
    rw [smooth_mul_rule j]
    simp only [D_add,D_mul,expScale_dd,expScale_d,mul_val,add_val]
    ring
  simp only [evenPart,oddPart,phaseB,phaseC,energy,DA,divergence,along,aGrad,dtotal,total_val,
    D_mul,de,mul_val,add_val,cn_val,expScale_d,Fin.sum_univ_three,ha 1 0,ha 2 0,ha 2 1]
  ring

def columnDrift (A : MatrixField) (j : Fin 3) := total fun i => D i (A i j)
def lowerTerm (v : VectorField) (z f : Smooth) := along v f+z*f

def fullOperator (A : MatrixField) (v : VectorField) (z f : Smooth) :=
  hessianOperator A f+lowerTerm v z f

theorem nondivergence_correction (A : MatrixField) (v : VectorField) (z f : Smooth) (x : V) :
    fullOperator A v z f x= DA A f x+lowerTerm (fun j => v j-columnDrift A j) z f x := by
  simp only [fullOperator,lowerTerm,along,columnDrift,hessianOperator,DA,divergence,aGrad,dtotal,
    D_mul,total_val,Fin.sum_univ_three,sub_val,add_val,mul_val]
  ring

private theorem estimate_cs_DA (A : MatrixField) {f : Smooth} (cf : CS f) : CS (DA A f) :=
  CS_total fun i => CS_D (CS_total fun j => CS_mul_left (CS_D cf j)) i

theorem cs_lower (v : VectorField) (z : Smooth) {f : Smooth} (cf : CS f) : CS (lowerTerm v z f) :=
  CS_add (CS_total fun i => CS_mul_left (CS_D cf i)) (CS_mul_left cf)

theorem cs_full (A : MatrixField) (v : VectorField) (z : Smooth) {f : Smooth} (cf : CS f) :
    CS (fullOperator A v z f) :=
  CS_add (CS_total fun i => CS_total fun j => CS_mul_left (CS_D (CS_D cf j) i)) (cs_lower v z cf)

def coefficientSq (v : VectorField) (z : Smooth) (x : V) := (∑ i,(v i x)^2)+(z x)^2

theorem lower_term_square (v : VectorField) (z f : Smooth) (x : V) :
    (lowerTerm v z f x)^2≤coefficientSq v z x*(gradSq f x+(f x)^2) := by
  simp only [lowerTerm,along,coefficientSq,gradSq,gradProd,total_val,add_val,mul_val,Fin.sum_univ_three]
  nlinarith only [sq_nonneg (v 0 x*D 1 f x-v 1 x*D 0 f x),
    sq_nonneg (v 0 x*D 2 f x-v 2 x*D 0 f x),sq_nonneg (v 1 x*D 2 f x-v 2 x*D 1 f x),
    sq_nonneg (v 0 x*f x-z x*D 0 f x),sq_nonneg (v 1 x*f x-z x*D 1 f x),
    sq_nonneg (v 2 x*f x-z x*D 2 f x)]

private theorem grad_pos (f : Smooth) (x : V) : 0≤gradSq f x := by
  simp only [gradSq,gradProd,total_val,mul_val]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem zero_off {f : Smooth} {x : V} (outside : x∉tsupport f.value) :
    f x=0 ∧ gradSq f x=0 := by
  exact ⟨(not_mem_tsupport_iff_eventuallyEq.mp outside).self_of_nhds,by
    simp only [gradSq,gradProd,total_val,mul_val,D_off outside,mul_zero,Finset.sum_const_zero]⟩

private theorem int_weighted_add (t : ℝ) (p : Smooth) {a b : Smooth} (ca : CS a) (cb : CS b) :
    weighted t p (a+b)=weighted t p a+weighted t p b := by
  have h : square (expScale t p)*(a+b)=square (expScale t p)*a+square (expScale t p)*b := by
    apply Smooth.mk.injEq .. |>.mpr; funext x
    change (square (expScale t p)*(a+b)) x=(square (expScale t p)*a+square (expScale t p)*b) x
    simp only [mul_val,add_val]; ring
  rw [weighted,h,int_add (CS_mul_left ca) (CS_mul_left cb)]
  rfl

private theorem int_weighted_scale (t : ℝ) (p a : Smooth) (s : ℝ) :
    weighted t p (cn s*a)=s*weighted t p a := by
  have h : square (expScale t p)*(cn s*a)=cn s*(square (expScale t p)*a) := by
    apply Smooth.mk.injEq .. |>.mpr; funext x
    change (square (expScale t p)*(cn s*a)) x=(cn s*(square (expScale t p)*a)) x
    simp only [mul_val,cn_val]; ring
  rw [weighted,h,int_scale]; rfl

private theorem weighted_mono (t : ℝ) (p : Smooth) {a b : Smooth} (ca : CS a) (cb : CS b)
    (le : ∀ x, a x≤b x) : weighted t p a≤weighted t p b :=
  int_mono (CS_mul_left ca) (CS_mul_left cb) fun x => mul_le_mul_of_nonneg_left (le x) (mul_self_nonneg _)

/-- A true nondivergence test with a first-order drift and potential. The
coefficient bound includes the column divergence of the physical matrix. -/
theorem absorb_lower_terms (A : MatrixField) (v : VectorField) (z p f : Smooth) (cf : CS f)
    {t C H : ℝ} (t1 : 1≤t) (cp : 0≤C) (large : 4*C*H≤t)
    (small : ∀ x∈tsupport f.value, coefficientSq (fun j => v j-columnDrift A j) z x≤H)
    (principal : t^3*weighted t p (square f)+t*weighted t p (gradSq f)≤
      C*weighted t p (square (DA A f))) :
    t^3*weighted t p (square f)+t*weighted t p (gradSq f)≤4*C*weighted t p (square (fullOperator A v z f)) := by
  let L := fullOperator A v z f
  let u := fun j => v j-columnDrift A j
  have pc := estimate_cs_DA A cf
  have lc : CS L := cs_full A v z cf
  have fc : CS (square f) := CS_mul_right cf
  have gc := grad_cs cf
  have bound := weighted_mono t p (CS_mul_right pc)
    (CS_add (CS_mul_left (CS_mul_right lc)) (CS_mul_left (CS_add gc fc)))
    (a:=square (DA A f)) (b:=cn 2*square L+cn (2*H)*(gradSq f+square f)) (fun x => by
      have eq : L x=DA A f x+lowerTerm u z f x := nondivergence_correction A v z f x
      have val : (lowerTerm u z f x)^2≤H*(gradSq f x+(f x)^2) := by
        have per := lower_term_square u z f x
        by_cases hx : x∈tsupport f.value
        · exact per.trans (mul_le_mul_of_nonneg_right (small x hx) (add_nonneg (grad_pos f x) (sq_nonneg _)))
        · rw [(zero_off hx).1,(zero_off hx).2] at per ⊢
          simpa using per
      simp only [square,mul_val,add_val,cn_val]
      nlinarith only [sq_nonneg (L x+lowerTerm u z f x),val,congrArg (·^2) (show DA A f x=L x-lowerTerm u z f x by linarith)])
  rw [int_weighted_add (a:=cn 2*square L) (b:=cn (2*H)*(gradSq f+square f)) _ _ (CS_mul_left (CS_mul_right lc)) (CS_mul_left (CS_add gc fc)),
    int_weighted_scale,int_weighted_scale,int_weighted_add _ _ gc fc] at bound
  have fg : 0≤weighted t p (gradSq f) := integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (grad_pos f x)
  have ff : 0≤weighted t p (square f) := integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have t3 : t≤t^3 := by nlinarith only [mul_nonneg (show 0≤t*(t+1) by positivity) (sub_nonneg.mpr t1)]
  nlinarith only [principal,mul_le_mul_of_nonneg_left bound cp,
    mul_le_mul_of_nonneg_right large fg,mul_le_mul_of_nonneg_right (large.trans t3) ff]

end QSR.Divergence
#print axioms QSR.Divergence.conjugation
#print axioms QSR.Divergence.nondivergence_correction
#print axioms QSR.Divergence.absorb_lower_terms
