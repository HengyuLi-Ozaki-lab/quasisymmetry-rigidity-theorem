import QSR.Release2.front_coordinates.periodic_labels

noncomputable section
namespace QSR.FrontPeriodic
open Set Function Filter QSR.ProjectedTransport
open scoped Topology ContDiff

structure LocalBackground (T : ℝ) (I J : Set ℝ) where
  a : ℝ×ℝ→ℝ
  C : ℝ×ℝ→ℝ
  g : ℝ×ℝ→ℝ
  sa : ∀ p∈I ×ˢ J, ContDiffAt ℝ ∞ a p
  sc : ∀ p∈I ×ˢ J, ContDiffAt ℝ ∞ C p
  cg : ∀ p∈I ×ˢ J, ContinuousAt g p
  nz : ∀ p∈I ×ˢ J, a p≠0
  A : LocalLoop T I J
  H : LocalLoop T I J
  bθ : LocalLoop T I J
  S : Fin 3→LocalLoop T I J
  D : Fin 3→LocalLoop T I J
  A₀ : Fin 3→LocalLoop T I J
  N : Fin 3→LocalLoop T I J

structure LocalData (T : ℝ) (I J : Set ℝ) where
  b : ℝ×ℝ→ℝ
  sb : ∀ p∈I ×ˢ J, ContDiffAt ℝ ∞ b p
  delta : LocalLoop T I J
  s : LocalLoop T I J
  innerU : LocalLoop T I J
  transverseU : LocalLoop T I J

variable {T : ℝ} {K M I J : Set ℝ}
namespace Clamp
variable (b : Clamp K I) (c : Clamp M J)

def background (p : LocalBackground T I J) : JointBackground T where
  b l := {
    a := fun r => p.a (b.pair c (l,r))
    C := fun r => p.C (b.pair c (l,r))
    g := fun r => p.g (b.pair c (l,r))
    smoothA := (b.scalar_smooth c p.sa).comp (contDiff_const.prodMk contDiff_id)
    smoothC := (b.scalar_smooth c p.sc).comp (contDiff_const.prodMk contDiff_id)
    a_ne r := p.nz _ ⟨b.inside l,c.inside r⟩
    A := b.extendRow c p.A l
    H := b.extendRow c p.H l
    bθ := b.extendRow c p.bθ l
    S i := b.extendRow c (p.S i) l
    D i := b.extendRow c (p.D i) l
    A₀ i := b.extendRow c (p.A₀ i) l
    N i := b.extendRow c (p.N i) l }
  sa := b.scalar_smooth c p.sa
  sc := b.scalar_smooth c p.sc
  cg := continuous_iff_continuousAt.mpr fun _ => (p.cg _ ⟨b.inside _,c.inside _⟩).comp (b.pair_smooth c).continuous.continuousAt
  sA := b.extendRow_joint c _
  sH := b.extendRow_joint c _
  bθ := b.extendRow_joint c _
  sS i := b.extendRow_joint c (p.S i)
  sD i := b.extendRow_joint c (p.D i)
  sA₀ i := b.extendRow_joint c (p.A₀ i)
  sN i := b.extendRow_joint c (p.N i)

def data (p : LocalBackground T I J) (d : LocalData T I J) (l : ℝ) : Data T where
  a := ((b.background c p).b l).a
  C := ((b.background c p).b l).C
  b := fun r => d.b (b.pair c (l,r))
  sa := ((b.background c p).b l).smoothA
  sc := ((b.background c p).b l).smoothC
  sb := (b.scalar_smooth c d.sb).comp (contDiff_const.prodMk contDiff_id)
  an := ((b.background c p).b l).a_ne
  delta := b.extendRow c d.delta l
  s := b.extendRow c d.s l
  innerU := b.extendRow c d.innerU l
  transverseU := b.extendRow c d.transverseU l

/-- One germ of equality at each label, irrespective of angle, yields all physical
coefficient identities throughout a neighborhood of the compact band. -/
theorem background_data_agree (p : LocalBackground T I J) (d : LocalData T I J)
    {w : ℝ×ℝ} (h : w∈K ×ˢ M) : ∀ᶠ v : ℝ×ℝ in 𝓝 w,
    let back := (b.background c p).b v.1
    let dat := b.data c p d v.1
    back.a v.2=p.a v ∧ back.C v.2=p.C v ∧ back.g v.2=p.g v ∧ dat.b v.2=d.b v ∧
    ∀ t, let x := (v.2,t)
         let z := (v.1,x)
         back.A x=p.A.val z ∧ back.H x=p.H.val z ∧ back.bθ x=p.bθ.val z ∧
         dat.delta x=d.delta.val z ∧ dat.s x=d.s.val z ∧
         dat.innerU x=d.innerU.val z ∧ dat.transverseU x=d.transverseU.val z ∧
         ∀ i, back.S i x=(p.S i).val z ∧ back.D i x=(p.D i).val z ∧
           back.A₀ i x=(p.A₀ i).val z ∧ back.N i x=(p.N i).val z := by
  filter_upwards [b.pair_germ c h] with v hit
  have e₁ : b.val v.1=v.1 := congrArg Prod.fst hit
  have e₂ : c.val v.2=v.2 := congrArg Prod.snd hit
  simp [background,data,extendRow,pair,args,e₁,e₂]
end Clamp

#print axioms Clamp.background_data_agree
end QSR.FrontPeriodic
