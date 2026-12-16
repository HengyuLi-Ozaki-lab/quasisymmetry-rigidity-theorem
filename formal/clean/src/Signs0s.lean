import Final0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {A M : IntermediateField ℂ K} [Algebra A M] [Fits A M] [FiniteDimensional A M]

/-- Each conjugate can have its own negative real residue. -/
theorem negative_trace [Algebra.IsSeparable A M]
    (E : Type) [Field E] [IsAlgClosed E] [Algebra K E] [Algebra A E]
    (matchE : ∀ a:A, algebraMap A E a = algebraMap K E (a:K)) (O : ValuationSubring K)
    (co : ConstantsIn O) (x : M)
    (test : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) →
      ∃ c : ℝ, c < 0 ∧ Reduces P ((x:K)-algebraMap ℂ K (c:ℂ)) 0) :
    Algebra.trace A M x ≠ 0 := by
  classical
  obtain ⟨T,agree⟩ := extend_val O (algebraMap K E)
  have single (f : M →ₐ[A] E) :
      ∃ c : ℝ, c < 0 ∧ Reduces T (f x - algebraMap K E (algebraMap ℂ K (c:ℂ))) 0 := by
    let U := T.comap f.toRingHom
    obtain ⟨P,hP⟩ := extend_val U (algebraMap M K)
    have pc (z : M) : (z:K)∈P ↔ f z∈T := (hP z).symm
    have cmp (a : A) : (a:K)∈O ↔ (a:K)∈P := by
      have ev : ((algebraMap A M a:M):K) = (a:K) := Fits.agree a
      have e := pc (algebraMap A M a)
      rw [ev,AlgHom.commutes] at e
      rw [matchE] at e
      exact (agree _).trans e.symm
    obtain ⟨c,nc,sm⟩ := test P cmp
    refine ⟨c,nc,?_⟩
    let a := algebraMap ℂ A (c:ℂ)
    let z := x - algebraMap A M a
    have e : (z:K) = (x:K)-algebraMap ℂ K (c:ℂ) := by
      change (x:K)-((algebraMap A M a:M):K) = _
      rw [Fits.agree]
      rfl
    rw [←e] at sm
    have g := (small_map (x:=z) P (algebraMap M K) hP).mpr sm
    have r : Reduces T (f z) 0 := (small_map T f.toRingHom (O:=U) (fun _ => Iff.rfl)).mp g
    rw [show z=x - algebraMap A M a from rfl,map_sub,AlgHom.commutes,matchE] at r
    exact r
  choose c nc val using single
  have red := sum_small Finset.univ val
  obtain ⟨φ⟩ : Nonempty (M →ₐ[A] E) := Fintype.card_pos_iff.mp (by
    rw [AlgHom.card]
    exact Module.finrank_pos)
  have neg : (∑ f, c f) < 0 := Finset.sum_neg (fun f _ => nc f) ⟨φ,Finset.mem_univ _⟩
  intro bad
  rw [Finset.sum_sub_distrib,← trace_eq_sum_embeddings E,bad,map_zero,
    zero_sub,← map_sum,← map_sum,← Complex.ofReal_sum,← map_neg,← map_neg] at red
  have back := (small_map T (algebraMap K E) agree).mpr red
  have n : -((∑ f, c f : ℝ):ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr neg.ne)
  exact ((map_ne_zero (putConstant co)).mpr n) ((co.specialize _).unique back)

theorem signed_barrier [Algebra.IsSeparable A M] (Y : K) (eq : A = IntermediateField.adjoin ℂ {Y})
    (stable : Stable δ M) (inside : Y∈M) (nd : δ Y ≠ 0) (x : M)
    (fin : Mild Y x)
    (lim : ∀ O : ValuationSubring K, ConstantsIn O → Y∉O → Reduces O ((x:K)/Y) 0)
    (zero : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O Y 0 → Reduces O (x:K) 0)
    (endval : ∀ P : ValuationSubring K, ConstantsIn P → Y∉P →
      ∃ c : ℝ, c < 0 ∧ Reduces P ((x:K)-2*Y*δ (x:K)/δ Y-algebraMap ℂ K (c:ℂ)) 0) : False := by
  let y : A := ⟨Y,by rw [eq];exact IntermediateField.mem_adjoin_simple_self ℂ Y⟩
  have sd : Stable (partialD Y) A := by rw [eq];exact partial_base nd
  have sD := partial_field inside stable
  have tr := free nd
  obtain ⟨O,co,out⟩ := place_over_field ℂ tr
  have hx := trace_vanish Y eq tr x fin lim zero
  have hv := operator_trace sd sD y x
  rw [hx,map_zero,mul_zero,sub_zero] at hv
  apply negative_trace (A:=A) (AlgebraicClosure K) (fun _ => rfl) O co _ _ hv
  intro P cmp
  have n : Y∉P := fun i => out ((cmp y).mpr i)
  have step : ((x-(2*y) • restricted sD x : M):K) = (x:K)-2*Y*δ (x:K)/δ Y := by
    rw [Algebra.smul_def]
    change (x:K)-((algebraMap A M (2*y):M):K) * partialD Y (x:K) = _
    rw [Fits.agree,partialD,Derivation.smul_apply,smul_eq_mul]
    change (x:K)- (2*Y) * ((δ Y)⁻¹*δ (x:K)) = _
    ring
  rw [step]
  exact endval P (same_constants co cmp) n

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {Y : K}

def NegativeEnd (h : Ready u m) (P : ValuationSubring K) : Prop :=
  Reduces P (traceTerm h/mass h) 0 ∧
  ∃ c : ℝ, c < 0 ∧ Reduces P
    (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)-algebraMap ℂ K (c:ℂ)) 0

def SignedException (h : Ready u m) : Prop :=
  (∃ P : ValuationSubring K, ConstantsIn P ∧ mass h ∉ P ∧ ¬StrongEnd h P ∧ ¬NegativeEnd h P) ∨
  Stationary h (mass h)

theorem SignedException.weaken (s : SignedException h) : Exception h := by
  rcases s with ⟨P,co,out,b,_⟩ | st
  · exact .inl ⟨P,co,out,b⟩
  · exact .inr st

theorem signed_stationary {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (nd : δ (mass h) ≠ 0)
    (lim : ∀ P : ValuationSubring K, ConstantsIn P → mass h ∉ P → NegativeEnd h P) :
    Stationary h (mass h) := by
  by_contra no
  have inside := mass_mem h
  obtain ⟨fin,zero⟩ := finite_terms gen rank inside nd no
  have extn := finite_coordinate gen rank inside (free nd)
  let A := IntermediateField.adjoin ℂ {mass h}
  let M := intrinsic h
  letI : Algebra A M := (IntermediateField.inclusion extn.1).toAlgebra
  haveI : Fits A M := ⟨fun _=>rfl⟩
  haveI : FiniteDimensional A M := finite_extension extn
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  let x : M := ⟨traceTerm h,div_mem (pow_mem inside 2) (intrinsic_stable h _ inside)⟩
  exact signed_barrier (A:=A) (M:=M) (mass h) rfl (intrinsic_stable h) inside nd x fin
    (fun P co pole => (lim P co pole).1) zero
    (fun P co pole => (lim P co pole).2)

theorem signed_alternative {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (nd : δ (mass h) ≠ 0)
    (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h) :
    SignedException h := by
  apply or_iff_not_imp_left.mpr
  intro absent
  apply signed_stationary gen rank nd
  intro P co pole
  by_cases e : StrongEnd h P
  · obtain ⟨_,ep,lim⟩ := physical_end r rows ends co e.1 e.2.1 e.2.2
    refine ⟨lim,-(m.a*m.b),neg_neg_of_pos m.laws.elliptic,?_⟩
    rw [Complex.ofReal_neg,Complex.ofReal_mul]
    exact shift_end co ep
  exact Classical.byContradiction (fun b => absent ⟨P,co,pole,e,b⟩)

end QSR.Integration.Ord.AxisField.Lower.Time0s
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

theorem witness_signs0s (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0s.SignedException h ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  have ends := endsW0j h r rows l2 f rank
  obtain ⟨P,ex⟩ := per.exists
  have tk : Transcendental ℂ (Third.k h) := by
    intro alg
    have tr := transcendentalU0e h ex.trajectory alg
    have all (O : ValuationSubring K) (co : ConstantsIn O) (pole : Third.j h ∉ O) :
        Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
          (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co) := by
      have pr := principal0b h r rows l2 f rank alg co pole
      have pf := profile0c h l2 f rank co pole pr
      have sm := same0d h r rows alg co pr pf
      have fc := faces0e h r rows alg co pr sm
      refine ⟨pr,pf,sm,fc,fun out => ?_⟩
      have sf := sharp0f h r rows l2 f rank co pole alg pr fc out
      exact ⟨sf,sharp0g h r rows co pr sf⟩
    obtain ⟨O,co,out⟩ := place_over_field ℂ tr
    have sw := poleU0e h r rows l2 f rank alg co out
    have sj : Third.j h ∉ O := by
      intro mem
      apply sw
      rw [Ord.AxisField.Lower.shear h]
      exact O.toSubring.mul_mem (co _) mem
    have up := fun O => poleU0e h r rows l2 f rank alg (O:=O)
    have sh := ((all O co sj).2.2.2.2 out).2
    exact noCubic0h h r rows tr (cubic0g h r rows l2 f rank ⟨O,co,sh⟩ all up)
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have pole := mass_pole r rows ends co out
  have nd : δ (mass h) ≠ 0 := by
    intro hd
    obtain ⟨c,e⟩ := (constant_iff _).mp hd
    exact pole (by rw [e];exact co c)
  have bd := bounded0i h r rows l2 f rank
  have pd : PoleDataW0 h := .inl ⟨tk,place_over_field ℂ tk,
    fun _ co => regularPoleW0 h r rows l2 f rank co⟩
  have exc := signed_alternative (l2.trans f.second_tuple_layer) rank nd r rows ends
  refine ⟨Ω,B,p,ψ,u,m,r,h,ho,he,hq,sec,rows,sel,per,le_antisymm rank ex.bounds.1,ends,Time0s.free nd,exc,
    pd,tk,freeW0i h tk bd,bd,?_⟩
  intro O co out bad mw
  have e := physical_end r rows ends co out bad mw
  exact ⟨e.1,e.2.1⟩

#print axioms QSR.Integration.witness_signs0s
end QSR.Integration
namespace QSR.Integration.Ord.AxisField.Lower.Time0s

end QSR.Integration.Ord.AxisField.Lower.Time0s
