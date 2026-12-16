import Corrected
import Taylor

/-! From equations on actual smooth two-dimensional germs to the corrected
six obstructions. The existence and simultaneous calibration of the germs
on a magnetic axis are separate questions. -/
noncomputable section
namespace QSR.Projection.Gauged.Taylor
open Filter
open scoped Topology
variable {A B C ι : Type*} {d : ℕ}

def Agree (d : ℕ) (u v : Series A) : Prop := ∀ n, n ≤ d → ∀ i, u n i = v n i

variable {u v w : Series A} {p q : Series B}
theorem Agree.refl (d : ℕ) (u : Series A) : Agree d u u := fun _ _ _ => rfl
theorem Agree.symm (h : Agree d u v) : Agree d v u := fun n a i => (h n a i).symm
theorem Agree.trans (h : Agree d u v) (k : Agree d v w) : Agree d u w :=
  fun n a i => (h n a i).trans (k n a i)
theorem Agree.lower (h : Agree d u v) {e : ℕ} (l : e ≤ d) : Agree e u v :=
  fun n a => h n (a.trans l)
theorem Agree.product [AddCommMonoid C] (pair : A → B → C)
    (h : Agree d u v) (k : Agree d p q) : Agree d (conv pair u p) (conv pair v q) := by
  intro n hn i
  unfold conv
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l _ => ?_
  have := Finset.mem_range.mp hj
  rw [h j (by omega), k (n-j) (by omega)]

variable {U V : Series (Vec ℝ)}
theorem Agree.dx (h : Agree (d+1) U V) : Agree d (dX U) (dX V) := by
  intro n hn i
  simp only [dX,h (n+1) (by omega)]
theorem Agree.dy (h : Agree (d+1) U V) : Agree d (dY U) (dY V) := by
  intro n hn i
  simp only [dY,h (n+1) (by omega)]
theorem Agree.rad (h : Agree d U V) : Agree d (radial U) (radial V) := by
  intro n hn i
  simp only [radial,h n hn]

def slopeP (c : Params ℝ ι) : Series ℝ := term 0 0 (-c.lam-c₁ c) +
  (fun n i => (c.n₂ - (c₁ c)^2 - 2*c.C₂)*ψ c n i)
def slopeC (c : Params ℝ ι) : Series ℝ :=
  term 0 0 (c₁ c) + (fun n i => 2*c.C₂ * ψ c n i)

/-- P is the relative displacement and V the s-column in the moving frame.
M, I and the two slopes are input profiles. R fixes the radial gauge.
The five equations are pointwise identities in a neighbourhood of zero. -/
structure Disk (c : Params ℝ ι) (m : Fin 5 → ℝ) (F : ι → Series (Vec ℝ)) (s : ι) where
  P : Triple
  V : Triple
  B : Triple
  M : Plane → ℝ
  I : Plane → ℝ
  C : Plane → ℝ
  R : Plane → ℝ
  dp : Plane → ℝ
  dc : Plane → ℝ
  sp : smoothVec P
  sv : smoothVec V
  sb : smoothVec B
  sm : smooth M
  si : smooth I
  sc : smooth C
  sr : smooth R
  sdp : smooth dp
  sdc : smooth dc
  pos : Agree 4 (vecCoeff P) (F s)
  vel : Agree 4 (vecCoeff V) (arc c F s)
  massJet : Agree 4 (coeff M) (mass c m)
  fluxJet : Agree 4 (coeff I) (fluxI c m)
  pairJet : Agree 4 (coeff C) (strengthPair c)
  gauge : Agree 4 (coeff R) (radialTarget c)
  pressure : Agree 3 (coeff dp) (slopeP c)
  pairing : Agree 3 (coeff dc) (slopeC c)
  field : (fun z => scale (M z) (B z)) =ᶠ[𝓝 0] ((fun z => scale (I z) (V z)) + spin c.a c.b P)
  ray : (fun z => dot (B z) (Euler P z)) =ᶠ[𝓝 0] R
  axial : (fun z => dot (B z) (V z)) =ᶠ[𝓝 0] C
  volume : (fun z => dot (V z) (cross (vecD (1,0) P z) (vecD (0,1) P z))) =ᶠ[𝓝 0] M
  curl : ((fun z => dot (vecD (1,0) B z) (vecD (0,1) P z)) -
    (fun z => dot (vecD (0,1) B z) (vecD (1,0) P z))) =ᶠ[𝓝 0]
      fun z => (-1:ℝ)*((M*dp + I*dc) z)

variable {c : Params ℝ ι} {m : Fin 5 → ℝ} {F : ι → Series (Vec ℝ)} {s : ι}
    (g : Disk c m F s)

theorem Disk.num : Agree 4 (vecCoeff (fun z => scale (g.M z) (g.B z))) (totalNum c m F s) := by
  rw [vec_congr g.field, vec_add (g.sv.scale g.si) (g.sp.spin ..),vec_scale g.si g.sv,vec_spin g.sp c]
  intro n hn i
  simp only [totalNum,Pi.add_apply,jterm,g.pos n hn,Agree.product scale g.fluxJet g.vel n hn i]

theorem Disk.fieldEq : Agree 4 (conv scale (mass c m) (vecCoeff g.B)) (totalNum c m F s) := by
  have e := g.num
  rw [vec_scale g.sm g.sb] at e
  exact (Agree.product scale g.massJet.symm (Agree.refl 4 (vecCoeff g.B))).trans e

theorem Disk.inner {G : Triple} {H : Series (Vec ℝ)} {Z : Plane → ℝ} {T : Series ℝ}
    (hg : smoothVec G) (hz : smooth Z) (ge : Agree 4 (vecCoeff G) H)
    (ze : Agree 4 (coeff Z) T) (eq : (fun z => dot (g.B z) (G z)) =ᶠ[𝓝 0] Z) :
    Agree 4 (conv dot (totalNum c m F s) H) (conv (· * ·) (mass c m) T) := by
  have e : (fun z => dot (scale (g.M z) (g.B z)) (G z)) =ᶠ[𝓝 0] g.M * Z := by
    filter_upwards [eq] with z hz'
    change dot (scale (g.M z) (g.B z)) (G z) = g.M z * Z z
    change dot (g.B z) (G z) = Z z at hz'
    rw [← hz']
    unfold dot scale
    ring
  have a := Taylor.congr e
  rw [vec_dot (g.sb.scale g.sm) hg,Taylor.mul g.sm hz] at a
  apply (Agree.product dot g.num ge).symm.trans
  rw [a]
  exact Agree.product _ g.massJet ze

include g in
theorem Disk.detEq :
    Agree 3 (conv dot (arc c F s) (conv cross (dX (F s)) (dY (F s)))) (mass c m) := by
  have h := Taylor.congr g.volume
  rw [vec_dot g.sv ((g.sp.D _).cross (g.sp.D _)),vec_cross (g.sp.D _) (g.sp.D _),
    vec_X g.sp,vec_Y g.sp] at h
  apply (Agree.product dot (g.vel.lower (show 3 ≤ 4 by decide))
    (Agree.product cross g.pos.dx g.pos.dy)).symm.trans
  rw [h]
  exact g.massJet.lower (by decide)

theorem Disk.curlEq :
    Agree 3 (conv dot (dX (vecCoeff g.B)) (dY (F s)) -
      conv dot (dY (vecCoeff g.B)) (dX (F s))) (curlTarget c) := by
  have h := Taylor.congr g.curl
  rw [Taylor.sub ((g.sb.D _).dot (g.sp.D _)) ((g.sb.D _).dot (g.sp.D _)),
    vec_dot (g.sb.D _) (g.sp.D _),vec_dot (g.sb.D _) (g.sp.D _),
    vec_X g.sb,vec_Y g.sb,vec_X g.sp,vec_Y g.sp,
    const_mul ((g.sm.prod g.sdp).plus (g.si.prod g.sdc)),
    Taylor.add (g.sm.prod g.sdp) (g.si.prod g.sdc),Taylor.mul g.sm g.sdp,Taylor.mul g.si g.sdc] at h
  have hm : Agree 3 (coeff g.M) (density c) :=
    fun n hn i => (g.massJet n (by omega) i).trans (mass_low c m (d:=4) le_rfl n (by omega) i)
  have hi : Agree 3 (coeff g.I) (current c) :=
    fun n hn i => (g.fluxJet n (by omega) i).trans ((current_low c m (d:=4) le_rfl).same n (by omega) i)
  intro n hn i
  have e := congrFun (congrFun h n) i
  simp only [Pi.sub_apply,Pi.add_apply,neg_one_mul,
    Agree.product dot (Agree.refl 3 (dX (vecCoeff g.B))) g.pos.dy n hn i,
    Agree.product dot (Agree.refl 3 (dY (vecCoeff g.B))) g.pos.dx n hn i,
    Agree.product (· * ·) hm g.pressure n hn i,Agree.product (· * ·) hi g.pairing n hn i] at e
  exact e

theorem balance_of_disks (z : ∀ s, Disk c m F s) :
    Balance c m F (fun s => vecCoeff (z s).B) := by
  refine ⟨fun s _ _ _ h => vec_support _ h,fun s => (z s).fieldEq,?_,?_,?_,?_⟩
  · intro s n _ hn i _
    have e := (z s).pos.rad
    rw [← vec_radial (z s).sp] at e
    exact (z s).inner (z s).sp.Euler (z s).sr e (z s).gauge (z s).ray n hn i
  · intro s n _ hn i _
    exact (z s).inner (z s).sv (z s).sc (z s).vel (z s).pairJet (z s).axial n hn i
  · exact fun s n _ hn i _ => (z s).detEq n hn i
  · exact fun s n _ hn i _ => (z s).curlEq n hn i

theorem six_of_disks {p : Position ℝ ι 2} {q : Position ℝ ι 3} {r : Position ℝ ι 4}
    (z : ∀ s, Nonempty (Disk c m (immersion c p q r) s))
    (dz : ∀ s, c.D 0 s = 0) (ha : c.a ≠ 0) (hk : ∀ s, c.k s ≠ 0) :
    let f := frame c
    let L := completeLayers c
    p = jet2 f L ∧ q = jet3 f L ∧ r = jet4 f L ∧ six f L :=
  force_six (balance_of_disks fun s => Classical.choice (z s)) dz ha hk

end QSR.Projection.Gauged.Taylor
