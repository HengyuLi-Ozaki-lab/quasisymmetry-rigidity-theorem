import PairW4b
import HiddenW4b
import FlowW4b
import FitW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


noncomputable def SystemW4b (O : ValuationSubring K) (σ : ℕ → K) (ρ : K)
    (p h j q r : Form65) : Prop :=
  let x := solveXW4b σ q r
  let v := solveVW4b σ q r
  let a₂ := σ 9 * σ 9
  let s := monW4a.eval σ
  AllRatesW4b O ρ a₂ (coreX140.eval σ - x) ∧
  AllRatesW4b O ρ a₂ (coreV140.eval σ - v) ∧
  AllRatesW4b O ρ s (varU139.eval σ - solveUW4b σ x v p) ∧
  AllRatesW4b O ρ s (varF139.eval σ - solveFW4b σ x v p h j) ∧
  AllRatesW4b O ρ s (varL139.eval σ - solveLW4b σ x v p h j) ∧
  AllRatesW4b O ρ a₂ (ρ*δ (σ 1) - flowGW4b σ x v) ∧
  AllRatesW4b O ρ s (ρ*δ (σ 13) - flowZW4b σ x v)

noncomputable def ScalarW4b (O : ValuationSubring K) (σ : ℕ → K) (ρ : K) : Prop :=
  Reduces O (detW4b σ) (-3) ∧ detW4b σ ≠ 0 ∧
  ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ ∧
    ((FirstW4a O σ γ ∧ GraphZeroW4a O σ ∧
      SystemW4b O σ ρ freeC0W4b freeH0W4b freeD0W4b freeQ0W4b freeR0W4b) ∨
     (SecondW4a O σ γ ∧ GraphOneW4a O σ ∧
      SystemW4b O σ ρ freeC1W4b freeH1W4b freeD1W4b freeQ1W4b freeR1W4b))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {σ : ℕ → K} {η ρ : K}
    {aa d : ResidueField O}

theorem systemW4b (co : ConstantsIn O) (c : Base139 O σ)
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mr : ρ ∈ intrinsic h) (mi : ∀ i, σ i ∈ intrinsic h)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (p t j q r : Form65)
    (e :
    Tiny134 O (monW4a.eval σ) ((hiddenW4b CuW4b CfW4b ClW4b CxW4b CvW4b p).eval σ) ∧
    Tiny134 O (monW4a.eval σ) ((hiddenW4b HuW4b HfW4b HlW4b HxW4b HvW4b t).eval σ) ∧
    Tiny134 O (monW4a.eval σ) ((hiddenW4b DuW4b DfW4b DlW4b DxW4b DvW4b j).eval σ) ∧
    Tiny134 O (σ 9*σ 9) ((pairW4b QxW4b QvW4b q).eval σ) ∧
    Tiny134 O (σ 9*σ 9) ((pairW4b RxW4b RvW4b r).eval σ)) :
    SystemW4b O σ ρ p t j q r := by
  let x := solveXW4b σ q r
  let v := solveVW4b σ q r
  obtain ⟨ep,eh,ej,eq,er⟩ := e
  obtain ⟨ex,ev⟩ := solvePairW4b co c eq er
  obtain ⟨eu,ef,el⟩ := solveHiddenW4b co c ex ev ep eh ej
  obtain ⟨eg,ez⟩ := flow_specW4b c law ex ev
  have fm := intrinsic131 h mi
  have md : detW4b σ ∈ intrinsic h :=
    sub_mem (mul_mem (fm QxW4b) (fm RvW4b)) (mul_mem (fm RxW4b) (fm QvW4b))
  have mx : x ∈ intrinsic h := div_mem
    (sub_mem (mul_mem (fm QvW4b) (fm r)) (mul_mem (fm RvW4b) (fm q))) md
  have mv : v ∈ intrinsic h := div_mem
    (sub_mem (mul_mem (fm RxW4b) (fm q)) (mul_mem (fm QxW4b) (fm r))) md
  have fill (a b k : Form65) : fillW4b σ x v a b k ∈ intrinsic h :=
    mul_mem (mul_mem (show (4:K) ∈ intrinsic h from natCast_mem (intrinsic h) 4) (mi 13))
      (add_mem (mul_mem (fm a) mx) (add_mem (mul_mem (fm b) mv) (fm k)))
  have mu : solveUW4b σ x v p ∈ intrinsic h := neg_mem (fill _ _ _)
  have mh : solveHW4b σ x v p t ∈ intrinsic h :=
    add_mem (mul_mem (fm _) mu) (fill _ _ _)
  have mj : solveDW4b σ x v p j ∈ intrinsic h :=
    add_mem (mul_mem (fm _) mu) (fill _ _ _)
  have m₃ : (3:K) ∈ intrinsic h := natCast_mem (intrinsic h) 3
  have m₆ : (6:K) ∈ intrinsic h := natCast_mem (intrinsic h) 6
  have mf : solveFW4b σ x v p t j ∈ intrinsic h :=
    div_mem (neg_mem (add_mem mh (mul_mem m₃ mj))) m₆
  have ml : solveLW4b σ x v p t j ∈ intrinsic h :=
    div_mem (sub_mem mh (mul_mem m₃ mj)) m₆
  have m₂ : (2:K) ∈ intrinsic h := natCast_mem (intrinsic h) 2
  have m₄ : (4:K) ∈ intrinsic h := natCast_mem (intrinsic h) 4
  have mp : pulseW4b σ ∈ intrinsic h :=
    add_mem (mul_mem (mul_mem (mul_mem (mi 9) (pow_mem (mul_mem (mi 2) (mi 10)) 2))
      (pow_mem (mi 13) 2)) (pow_mem (mi 1) 3))
      (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem m₄ (mi 9)) (mi 2)) (mi 10))
        (mi 11)) (mi 13)) (pow_mem (mi 1) 2))
  have me := mul_mem (mul_mem m₂ (mi 13)) (pow_mem (mi 1) 2)
  have mg : flowGW4b σ x v ∈ intrinsic h :=
    sub_mem (mul_mem (mi 1) (add_mem (add_mem (add_mem (one_mem _) (mi 1)) me) mp))
      (mul_mem (pow_mem (mi 1) 2) (add_mem mx mv))
  have mz : flowZW4b σ x v ∈ intrinsic h :=
    mul_mem (mi 13) (add_mem (sub_mem (sub_mem (neg_mem (mi 1)) me) (mul_mem m₂ mp))
      (mul_mem (mi 1) (add_mem (mul_mem m₂ mx) mv)))
  have close {s a b : K} (ma : a ∈ intrinsic h) (mb : b ∈ intrinsic h)
      (sm : Tiny134 O s (a-b)) : AllRatesW4b O ρ s (a-b) :=
    allRatesW4b h tan nd scale mr (sub_mem ma mb) sm
  exact ⟨close (fm coreX140) mx ex,close (fm coreV140) mv ev,close (fm varU139) mu eu,
    close (fm varF139) mf ef,close (fm varL139) ml el,
    close (mul_mem mr (intrinsic_stable h _ (mi 1))) mg eg,
    close (mul_mem mr (intrinsic_stable h _ (mi 13))) mz ez⟩

theorem scalarW4b (co : ConstantsIn O) (c : Base139 O σ)
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mr : ρ ∈ intrinsic h) (mi : ∀ i, σ i ∈ intrinsic h)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (graph : GraphW4a O σ) (o : RowsW4b O σ (monW4a.eval σ)) :
    ScalarW4b O σ ρ := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,b,_,γ,ng,rg,m⟩ := graph
  have rd := det_resW4b co c
  refine ⟨rd,rd.nonzero (by norm_num),γ,ng,rg,?_⟩
  rcases m with ⟨m,jets⟩|⟨m,jets⟩
  · refine .inl ⟨m,jets,?_⟩
    apply systemW4b h co c tan nd scale mr mi law
    exact fit0W4b co c ra na b o rg m
  · refine .inr ⟨m,jets,?_⟩
    apply systemW4b h co c tan nd scale mr mi law
    exact fit1W4b co c ra na b o rg m

end QSR.Integration.Ord.AxisField.Lower
