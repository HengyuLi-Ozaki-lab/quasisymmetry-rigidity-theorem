import Transport0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {A M : IntermediateField ℂ K} [Algebra A M] [Fits A M]
  [FiniteDimensional A M] [Algebra.IsSeparable A M]
variable {O P : ValuationSubring K}

theorem same_constants (co : ConstantsIn O)
    (cmp : ∀ a:A, (a:K)∈O ↔ (a:K)∈P) : ConstantsIn P :=
  fun c => (cmp (algebraMap ℂ A c)).mp (co c)

theorem trace_mul_small (O : ValuationSubring K) (b : A) (x : M)
    (sm : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) → Reduces P ((b:K)*(x:K)) 0) :
    Reduces O ((b:K) * ((Algebra.trace A M x : A) : K)) 0 := by
  have c : ((algebraMap A M b:M):K) = (b:K) := Fits.agree b
  have tst (P : ValuationSubring K) (cmp : ∀ a:A, (a:K)∈O ↔ (a:K)∈P) :
      Reduces P (((b • x):M):K) 0 := by
    rw [Algebra.smul_def]
    change Reduces P (((algebraMap A M b:M):K)*(x:K)) 0
    rw [c]
    exact sm P cmp
  have test := trace_small (A:=A) O _ tst
  rw [map_smul,smul_eq_mul] at test
  exact test

theorem trace_vanish (Y : K) (eq : A = IntermediateField.adjoin ℂ {Y})
    (tr : Transcendental ℂ Y) (x : M)
    (fin : Mild Y x)
    (lim : ∀ O : ValuationSubring K, ConstantsIn O → Y∉O → Reduces O ((x:K)/Y) 0)
    (zero : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O Y 0 → Reduces O (x:K) 0) :
    Algebra.trace A M x = 0 := by
  let b : A := ⟨Y,by rw [eq];exact IntermediateField.mem_adjoin_simple_self ℂ Y⟩
  have mem : (↑(Algebra.trace A M x):K) ∈ IntermediateField.adjoin ℂ {Y} := by
    rw [← eq];exact Subtype.property _
  apply Subtype.ext
  change (↑(Algebra.trace A M x):K) = 0
  apply vanish tr mem
  · intro c O co sm
    let s := b-algebraMap ℂ A c
    exact trace_mul_small O s x fun P cmp =>
      fin c P (same_constants co cmp) ((same_base cmp s).mp sm)
  · intro O co out
    rw [div_eq_inv_mul]
    apply trace_mul_small O b⁻¹ x
    intro P cmp
    have v := lim P (same_constants co cmp) (fun a => out ((cmp b).mpr a))
    rw [div_eq_inv_mul] at v
    exact v
  · intro O co sm
    exact trace_small O x fun P cmp => zero P (same_constants co cmp) ((same_base cmp b).mp sm)

theorem trace_nonzero (O : ValuationSubring K) (co : ConstantsIn O) (x : M) {c : ℂ} (nc : c≠0)
    (test : ∀ P : ValuationSubring K, (∀ a:A, (a:K)∈O ↔ (a:K)∈P) →
      Reduces P ((x:K)-algebraMap ℂ K c) 0) : Algebra.trace A M x ≠ 0 := by
  let v := algebraMap ℂ A c
  have cv : ((algebraMap A M v:M):K) = algebraMap ℂ K c :=
    Fits.agree v
  have sm : Reduces O (↑(Algebra.trace A M (x-algebraMap A M v)):K) 0 := by
    apply trace_small
    intro P cmp
    change Reduces P ((x:K)-((algebraMap A M v:M):K)) 0
    rw [cv]
    exact test P cmp
  intro bad
  rw [map_sub,bad,zero_sub,Algebra.trace_algebraMap] at sm
  have e : (↑(-(Module.finrank A M • v)):K) =
      algebraMap ℂ K (-((Module.finrank A M : ℕ):ℂ)*c) := by
    rw [neg_mul,map_neg,map_mul,map_natCast,nsmul_eq_mul]
    simp [v]
  rw [e] at sm
  have n : Module.finrank A M ≠ 0 := ne_of_gt Module.finrank_pos
  have nz : -((Module.finrank A M : ℕ):ℂ)*c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr n)) nc
  exact ((map_ne_zero (putConstant co)).mpr nz) ((co.specialize _).unique sm)

end QSR.Integration.Ord.AxisField.Lower.Time0s
