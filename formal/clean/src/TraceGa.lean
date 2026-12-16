import Final0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TraceGa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r Time0s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {A M : IntermediateField ℂ K} [Algebra A M] [Time0s.Fits A M] [FiniteDimensional A M]

/-- One fixed valuation gives a strictly negative term. Other conjugates allow zero. -/
theorem negative_trace_at [Algebra.IsSeparable A M]
    (E : Type) [Field E] [IsAlgClosed E] [Algebra K E] [Algebra A E]
    (matchE : ∀ a:A, algebraMap A E a = algebraMap K E (a:K)) (O : ValuationSubring K)
    (co : ConstantsIn O) (x : M)
    (strict : ∃ c : ℝ, c < 0 ∧ Reduces O ((x:K)-algebraMap ℂ K (c:ℂ)) 0)
    (test : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) →
      ∃ c : ℝ, c ≤ 0 ∧ Reduces P ((x:K)-algebraMap ℂ K (c:ℂ)) 0) :
    Algebra.trace A M x ≠ 0 := by
  classical
  obtain ⟨T,agree⟩ := extend_val O (algebraMap K E)
  have single (f : M →ₐ[A] E) :
      ∃ c : ℝ, c ≤ 0 ∧ Reduces T (f x - algebraMap K E (algebraMap ℂ K (c:ℂ))) 0 := by
    let U := T.comap f.toRingHom
    obtain ⟨P,hP⟩ := extend_val U (algebraMap M K)
    have pc (z : M) : (z:K)∈P ↔ f z∈T := (hP z).symm
    have cmp (a : A) : (a:K)∈O ↔ (a:K)∈P := by
      have ev : ((algebraMap A M a:M):K) = (a:K) := Time0s.Fits.agree a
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
      rw [Time0s.Fits.agree]
      rfl
    rw [←e] at sm
    have g := (small_map (x:=z) P (algebraMap M K) hP).mpr sm
    have r : Reduces T (f z) 0 := (small_map T f.toRingHom (O:=U) (fun _ => Iff.rfl)).mp g
    rw [show z=x - algebraMap A M a from rfl,map_sub,AlgHom.commutes,matchE] at r
    exact r
  choose c nc val using single
  have red := sum_small Finset.univ val
  let φ : M →ₐ[A] E :=
    { toRingHom := (algebraMap K E).comp (algebraMap M K)
      commutes' := by
        intro a
        change algebraMap K E ((algebraMap A M a : M) : K) = algebraMap A E a
        rw [Time0s.Fits.agree, matchE] }
  have agrees : Reduces O ((x:K)-algebraMap ℂ K ((c φ):ℂ)) 0 := by
    apply (small_map T (algebraMap K E) agree).mpr
    rw [map_sub]
    exact val φ
  have nφ : c φ < 0 := by
    obtain ⟨d,hd,rd⟩ := strict
    have e := (co.shift agrees).unique (co.shift rd)
    have same : c φ = d := Complex.ofReal_injective ((putConstant co).injective e)
    exact same.symm ▸ hd
  have neg : (∑ f, c f) < 0 := by
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_lt_sum (s:=Finset.univ) (f:=c) (g:=fun _ => (0:ℝ))
        (fun f _ => nc f) ⟨φ,Finset.mem_univ _,nφ⟩)
  intro bad
  rw [Finset.sum_sub_distrib,← trace_eq_sum_embeddings E,bad,map_zero,
    zero_sub,← map_sum,← map_sum,← Complex.ofReal_sum,← map_neg,← map_neg] at red
  have back := (small_map T (algebraMap K E) agree).mpr red
  have n : -((∑ f, c f : ℝ):ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr neg.ne)
  exact ((map_ne_zero (putConstant co)).mpr n) ((co.specialize _).unique back)

theorem signed_barrier_at [Algebra.IsSeparable A M] (Y : K) (eq : A = IntermediateField.adjoin ℂ {Y})
    (stable : Stable δ M) (inside : Y∈M) (nd : δ Y ≠ 0) (x : M)
    (fin : Mild Y x)
    (lim : ∀ O : ValuationSubring K, ConstantsIn O → Y∉O → Reduces O ((x:K)/Y) 0)
    (zero : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O Y 0 → Reduces O (x:K) 0)
    (O : ValuationSubring K) (co : ConstantsIn O) (out : Y∉O)
    (strict : ∃ c : ℝ, c < 0 ∧ Reduces O ((x:K)-2*Y*δ (x:K)/δ Y-algebraMap ℂ K (c:ℂ)) 0)
    (endval : ∀ P : ValuationSubring K, ConstantsIn P → Y∉P →
      ∃ c : ℝ, c ≤ 0 ∧ Reduces P ((x:K)-2*Y*δ (x:K)/δ Y-algebraMap ℂ K (c:ℂ)) 0) : False := by
  let y : A := ⟨Y,by rw [eq];exact IntermediateField.mem_adjoin_simple_self ℂ Y⟩
  have sd : Stable (partialD Y) A := by rw [eq];exact partial_base nd
  have sD := partial_field inside stable
  have tr := free nd
  have hx := trace_vanish Y eq tr x fin lim zero
  have hv := operator_trace sd sD y x
  rw [hx,map_zero,mul_zero,sub_zero] at hv
  have step : ((x-(2*y) • restricted sD x : M):K) = (x:K)-2*Y*δ (x:K)/δ Y := by
    rw [Algebra.smul_def]
    change (x:K)-((algebraMap A M (2*y):M):K) * partialD Y (x:K) = _
    rw [Time0s.Fits.agree,partialD,Derivation.smul_apply,smul_eq_mul]
    change (x:K)- (2*Y) * ((δ Y)⁻¹*δ (x:K)) = _
    ring
  apply negative_trace_at (A:=A) (AlgebraicClosure K) (fun _ => rfl) O co _ _ _ hv
  · rw [step]
    exact strict
  intro P cmp
  have n : Y∉P := fun i => out ((cmp y).mpr i)
  rw [step]
  exact endval P (same_constants co cmp) n

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {Y : K}

def NonpositiveEnd (h : Ready u m) (P : ValuationSubring K) : Prop :=
  Reduces P (traceTerm h/mass h) 0 ∧
  ∃ c : ℝ, c ≤ 0 ∧ Reduces P
    (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)-algebraMap ℂ K (c:ℂ)) 0

theorem signed_stationary_at {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (nd : δ (mass h) ≠ 0)
    (co : ConstantsIn O) (out : mass h∉O) (strict : NegativeEnd h O)
    (lim : ∀ P : ValuationSubring K, ConstantsIn P → mass h ∉ P → NonpositiveEnd h P) :
    Stationary h (mass h) := by
  by_contra no
  have inside := mass_mem h
  obtain ⟨fin,zero⟩ := finite_terms gen rank inside nd no
  have extn := finite_coordinate gen rank inside (free nd)
  let A := IntermediateField.adjoin ℂ {mass h}
  let M := intrinsic h
  letI : Algebra A M := (IntermediateField.inclusion extn.1).toAlgebra
  haveI : Time0s.Fits A M := ⟨fun _=>rfl⟩
  haveI : FiniteDimensional A M := finite_extension extn
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  let x : M := ⟨traceTerm h,div_mem (pow_mem inside 2) (intrinsic_stable h _ inside)⟩
  exact signed_barrier_at (A:=A) (M:=M) (mass h) rfl (intrinsic_stable h) inside nd x fin
    (fun P co pole => (lim P co pole).1) zero
    O co out strict.2 (fun P co pole => (lim P co pole).2)

end QSR.Integration.Ord.AxisField.Lower.TraceGa
