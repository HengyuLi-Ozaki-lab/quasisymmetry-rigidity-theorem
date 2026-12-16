import ShearGy
import BoundGy
import RowsGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}
open PackT
theorem approx.flat (e : p.approx x x₀ x₁ xq) : p.Flat x := ⟨e.member,x₀,e.small⟩

structure Physical (p : Reader h O s α D q ν b g) : Prop where
  time : s=(k h)⁻¹
  flow : p.Flow
  w : p.Flat (W h)
  x : p.Flat (X h)
  t : p.Flat (torque h/k h)

theorem Flat.delta (e : p.Flat x) (z : p.Physical) (m : x∈intrinsic h) :
    p.Flat (δ x) := by rw [z.flow _ m];exact z.x.neg.mul (e.euler m)

theorem Physical.fixed (z : p.Physical) (mx : x∈intrinsic h) (e : p.Flat x) (n : ℕ) :
    p.Flat (δ^[n] x) := by
  suffices δ^[n] x∈intrinsic h ∧ p.Flat (δ^[n] x) from this.2
  induction n with
  | zero => exact ⟨mx,e⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨intrinsic_stable h _ ih.1,ih.2.delta z ih.1⟩

theorem Physical.grow (z : p.Physical) (mx : x∈intrinsic h) (e : p.Flat (s*x)) (n : ℕ) :
    p.Flat (s*δ^[n] x) := by
  have ds : δ s= -(X h)*s := by rw [z.flow _ p.clock.ms,p.clock.ds,mul_one]
  suffices δ^[n] x∈intrinsic h ∧ p.Flat (s*δ^[n] x) from this.2
  induction n with
  | zero => exact ⟨mx,e⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨intrinsic_stable h _ ih.1,?_⟩
    have id : s*δ (δ^[n] x) = δ (s*δ^[n] x)+ X h*(s*δ^[n] x) := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ds]
      ring
    rw [id]
    exact (ih.2.delta z (mul_mem p.clock.ms ih.1)).add (z.x.mul ih.2)

theorem Physical.bound (z : p.Physical) (r : Remaining) : p.Bounds (symbolW0q h r) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have a : s*k h=1 := by rw [z.time,inv_mul_cancel₀ nk]
  have b : s*basis (symbolW0q h r)= c (m.a:ℂ) := by
    change s*(k h*c (m.a:ℂ))=c (m.a:ℂ)
    rw [←mul_assoc,a,one_mul]
  refine ⟨?_,b ▸ (show c (m.a:ℂ)≠0 from
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)),?_⟩
  · rw [b,show (c (m.a:ℂ))⁻¹=c ((m.a:ℂ)⁻¹) from (map_inv₀ _ _).symm]
    exact p.flat_c _
  have kg (n : ℕ) : p.Flat (s^1*δ^[n] (k h)) := by
    rw [pow_one]
    exact z.grow (x:=k h) (intrinsic_jets h 0).1 (by rw [a];exact p.flat_one) n
  have jg (n : ℕ) : p.Flat (s^0*δ^[n] (j h)) := by
    have u := z.w
    rw [shear] at u
    have f := (p.flat_c ((m.a:ℂ)⁻¹)).mul u
    change p.Flat (c ((m.a:ℂ)⁻¹)*(c (m.a:ℂ)*j h)) at f
    unfold c at f
    rw [map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero _).mpr
      (Complex.ofReal_ne_zero.mpr m.a_ne))] at f
    rw [pow_zero,one_mul]
    exact z.fixed (intrinsic_jets h 0).2 f n
  have wg : p.Flat (s^0*W h) := by rw [pow_zero,one_mul];exact z.w
  have re (x : ℝ) : p.Flat (s^0*realInclusion x) := by rw [pow_zero,one_mul];exact p.flat_c _
  have xg (n : ℕ) : p.Flat (s^0*δ^[n] (X h)) := by
    rw [pow_zero,one_mul]
    exact z.fixed (xm h) z.x n
  have tg (n : ℕ) : p.Flat (s^1*δ^[n] (torque h)) := by
    rw [pow_one]
    have eq : s*torque h=torque h/k h := by rw [z.time,div_eq_inv_mul]
    exact z.grow (x:=torque h) (torsion_mem h) (by rw [eq];exact z.t) n
  intro i hi
  interval_cases i
  · exact kg 0
  · exact jg 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kg 1
  · exact kg 2
  · exact kg 3
  · exact kg 4
  · exact kg 5
  · exact kg 6
  · exact jg 1
  · exact jg 2
  · exact jg 3
  · exact jg 4
  · exact jg 5
  · exact jg 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kg 7
  · exact jg 7
  · exact re (r.f₄ 0)
  · exact re (r.f₄ 1)
  · exact re (r.f₄ 2)
  · exact re (r.f₄ 3)
  · exact re (r.f₄ 4)
  · exact wg
  · exact xg 0
  · exact xg 1
  · exact xg 2
  · exact xg 3
  · exact xg 4
  · exact xg 5
  · exact xg 6
  · exact xg 7
  · exact xg 8
  · exact xg 9
  · exact tg 0
  · exact tg 1
  · exact tg 2
  · exact tg 3
  · exact tg 4
  · exact tg 5
  · exact tg 6
  · exact tg 7
  · exact tg 8
  · exact tg 9

theorem Physical.zero (z : p.Physical) (r : Remaining) (row : Expr68)
    (n : ℕ) {d : PackT.Data} (ok : trial row (n+1) d=true)
    (val : Correct (symbolW0q h r) 0 d) :
    p.read (source h r row)=0 := by
  have us := (runCode_spec h r (rawForm row (n+1))).plus val.neg
  rw [neg_zero,add_zero] at us
  have y := (z.bound r).transfer (a:=n) us ok
  change p.Flat (s^n*(k h^(n+1+1)*source h r row)) at y
  let v := s^n*(k h^(n+1+1)*source h r row)
  obtain ⟨a,e⟩ := y.top
  have f := p.tiny e (y:=s) (.inl rfl)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have id : (v-c a)*s*s=source h r row-c a*s^2 := by
    have j : s*k h=1 := by rw [z.time,inv_mul_cancel₀ nk]
    calc
      _ = (s*k h)^(n+2)*source h r row-c a*s^2 := by
          unfold v
          simp only [mul_pow,pow_succ]
          ring
      _ = _ := by rw [j,one_pow,one_mul]
  change p.read ((v-c a)*s*s)=0 at f
  rwa [id,map_sub,p.scale,p.ss,mul_zero,sub_zero] at f

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
