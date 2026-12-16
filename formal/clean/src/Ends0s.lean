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

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {Y : K}

def StrongEnd (h : Ready u m) (O : ValuationSubring K) : Prop :=
  k h∉O ∧ X h∉O ∧ W h∈O

def Stationary (h : Ready u m) (Y : K) : Prop :=
  ∃ (O : ValuationSubring K), ConstantsIn O ∧ ∃ c:ℂ,
    Reduces O (Y - algebraMap ℂ K c) 0 ∧ δ Y/(Y-algebraMap ℂ K c)∈O ∧
    (∀ z∈intrinsic h, δ z/z∈O) ∧ (∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0)

def Alternative (h : Ready u m) : Prop :=
  (∃ c:ℂ, mass h = algebraMap ℂ K c) ∨
  (∃ O : ValuationSubring K, ConstantsIn O ∧ mass h ∉ O ∧ ¬StrongEnd h O) ∨
  Stationary h (mass h)

theorem finite_small {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (inside : Y∈intrinsic h) (nd : δ Y ≠ 0)
    (no : ¬Stationary h Y) (c : ℂ) (co : ConstantsIn O)
    (sm : Reduces O (Y-algebraMap ℂ K c) 0) :
    Reduces O ((Y-algebraMap ℂ K c)/δ Y) 0 := by
  let z := Y-algebraMap ℂ K c
  have nz : z≠0 := fun e => nd (by rw [sub_eq_zero.mp e,Derivation.map_algebraMap])
  apply (small_iff (div_ne_zero nz nd)).mpr
  rw [inv_div]
  intro bd
  have out : z⁻¹∉O := (small_iff nz).mp sm
  have mem : z∈intrinsic h := sub_mem inside ((intrinsic h).algebraMap_mem c)
  have dz : δ z = δ Y := by rw [show z=Y-algebraMap ℂ K c from rfl,map_sub,Derivation.map_algebraMap,sub_zero]
  have reg : (1:K)*δ (z⁻¹)/z⁻¹ ∈ O := by
    rw [show (1:K)*δ (z⁻¹)/z⁻¹ = -(δ Y/z) by
      rw [one_mul,Derivation.leibniz_inv,smul_eq_mul,dz]
      field_simp
      ring]
    exact O.toSubring.neg_mem bd
  apply no
  refine ⟨O,co,c,sm,bd,?_⟩
  simpa only [one_mul] using pole_clockW0 gen rank co (inv_mem mem) out reg

theorem finite_terms {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (inside : mass h ∈ intrinsic h) (nd : δ (mass h) ≠ 0)
    (no : ¬Stationary h (mass h)) :
    Mild (mass h) (traceTerm h) ∧
    ∀ O : ValuationSubring K, ConstantsIn O → Reduces O (mass h) 0 → Reduces O (traceTerm h) 0 := by
  constructor
  · intro c O co sm
    have v := finite_small gen rank inside nd no c co sm
    have mem := as_member (co.shift sm)
    convert smulW1f v (O.toSubring.pow_mem mem 2) using 1
    unfold traceTerm
    ring
  · intro O co sm
    have v := finite_small gen rank inside nd no 0 co (by simpa only [map_zero,sub_zero] using sm)
    rw [map_zero,sub_zero] at v
    convert smulW1f v (as_member sm) using 1
    unfold traceTerm
    ring

open PackT

theorem physical_end (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (out : k h∉O) (bad : X h∉O) (mw : W h∈O) :
    GainsN1s h O ∧ EndpointW0r h r O ∧ Reduces O (traceTerm h/mass h) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨gains,head⟩ := common_checkedT1 r rows expansionFastT1 QSR.Integration.closedY O R mv ok
  obtain ⟨w,hw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  have endp := endpointW0r h r rows ends co out bad mw gains hw (head co _ hw)
  refine ⟨gains,endp,?_⟩
  obtain ⟨iv,eq,d,md,sq⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨nw,rc,_⟩ := EndW0r.needed mv iv md sq gains hw (head co _ hw)
  have num := g.te.mul (endp.2.2.2.1 w hw)
  rw [←mul_assoc,←pow_two,zero_mul] at num
  have den := rc.mul hw
  rw [mul_assoc] at den
  have q := num.div den (mul_ne_zero (by norm_num) nw)
  rw [zero_div,mul_div_mul_left _ _ (pow_ne_zero 2 g.ne)] at q
  exact q

theorem shift_end {r : Remaining} (co : ConstantsIn O) (ep : EndpointW0r h r O) :
    Reduces O (traceTerm h - 2*mass h*δ (traceTerm h)/δ (mass h) -
      algebraMap ℂ K (-((m.a:ℂ)*(m.b:ℂ)))) 0 := by
  have c := co.specialize (-((m.a:ℂ)*(m.b:ℂ)))
  rw [map_neg (putConstant co)] at c
  have v := (ep.2.2.2.2 co).sub c
  rw [sub_self] at v
  exact v

end QSR.Integration.Ord.AxisField.Lower.Time0s
