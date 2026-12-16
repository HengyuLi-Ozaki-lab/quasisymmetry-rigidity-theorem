import Contract37

/-! Read the algebraic traces on the measured mark. The radial symbol
comes from the measured slopes of both physical coordinates. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1950000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem frameG_real :
    coefficientsG h r = frameG (k h) (j h) (fr h r).a (fr h r).b
      (δ (k h)) (δ (j h)) ((fr h r).τ ()) := by
  have hk := (coeff h r).hk
  obtain ⟨x,y⟩ := magnetic_columns (domainParams h r) () hk δ.map_zero
  have inv : δ (1/k h) = -δ (k h)/(k h)^2 := by
    rw [deriv_div δ _ _ hk,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
  have prod : δ (k h*j h) = δ (k h)*j h + k h*δ (j h) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  have xe : (fr h r).BX () =
      (1,-δ (k h)/(k h)^2-(fr h r).τ ()*(k h*j h),
       δ (k h)*j h+k h*δ (j h)+(fr h r).τ ()/k h+(fr h r).b*k h) := by
    rw [←inv,←prod]
    exact x
  have ye : (fr h r).BY () =
      (0,-(fr h r).τ ()*k h-(fr h r).a/k h,δ (k h)-(fr h r).a*(k h*j h)) := y
  rw [coefficientsG,xe,ye]
  rfl

theorem lambda_G : (domainParams h r).lam = 2*(fr h r).τ () + (fr h r).a/(k h)^2 +
    (k h)^2*((fr h r).b+(fr h r).a*(j h)^2+δ (j h)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let a := (fr h r).a
  let b := (fr h r).b
  let l := (domainParams h r).lam
  change l = 2*((a/(k h)^2-(k h)^2*(b+a*(j h)^2+δ (j h))+l)/2-a/(k h)^2) +
    a/(k h)^2+(k h)^2*(b+a*(j h)^2+δ (j h))
  ring

theorem principal_G (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let c := coefficientsG h r
    let w := leadingQ h r f
    let a := (fr h r).a
    let l := (domainParams h r).lam
    let X := Xlead h r 1
    let Z := Ylead h r 1
    f.W 0 (c.yTrace w f.s-areaScale h r*(f.x*Z-f.y*X+f.x*f.s/4)) ∧
    f.W 0 (c.mTrace w f.s-j h*c.yTrace w f.s-dotScale h r*(3*f.y/2-1+(k h)^2*l/a)*f.s) := by
  have cf := coeff h r
  have ha : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  obtain ⟨xx,yy⟩ := measured_xy h r f mf
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have err := (f.radial_first hx hy).error
  have eq : leadingQ h r f = slotsG (k h) (j h) (fr h r).a (Xlead h r 1) (Ylead h r 1) f.s := rfl
  obtain ⟨ey,em⟩ := algebra_G (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h))
    ((fr h r).τ ()) (Xlead h r 1) (Ylead h r 1) f.s cf.hk ha
  rw [←frameG_real,←eq,←xx,←yy] at ey em
  rw [←lambda_G] at em
  have n48 : (48:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 48
  have n12 : (12:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 12
  dsimp only
  rw [areaScale,dotScale,ey,em]
  exact ⟨.left (div_mem (mul_mem (pow_mem cf.a 2) cf.jm) (mul_mem n48 (pow_mem cf.km 2))) err,
    .left (div_mem (pow_mem cf.a 2) (mul_mem n12 (pow_mem cf.km 6))) err⟩

end QSR.Integration.Ord.AxisField.Third
