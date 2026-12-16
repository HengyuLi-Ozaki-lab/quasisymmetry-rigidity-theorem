import JetW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

theorem nmem (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ) :
    ∀ j, j<16 → normalized σ j ∈ scaledRing σ := by
  intro j hj
  rw [normalized]
  split
  · rename_i h
    rcases h with rfl | rfl | rfl
    · exact gen σ 6
    · exact gen σ 7
    · exact gen σ 8
  exact (afterMap c fr sys).member j hj

theorem composed (σ : ℕ → K) (na : σ 9 ≠ 0) (nd : σ 10 ≠ 0) :
    (fun j => (scaleIn j).eval (normalized σ)) = chart σ := by
  funext j
  rw [scaleIn]
  by_cases hh : j=12 ∨ j=14 ∨ j=15
  · rw [if_pos hh]
    change σ 9 * σ 10 * normalized σ j = _
    rw [normalized,if_pos hh,mul_div_cancel₀ _ (mul_ne_zero na nd)]
  rw [if_neg hh]
  exact (show normalized σ j = _ from by rw [normalized,if_neg hh])

theorem interpreted (c : Base139 O σ) (nd : σ 10≠0)
    {input out small hi w v : Form65} (chk : exact133 (testRow input out small hi w v)=true) :
    let τ := normalized σ
    input.eval (chart σ)=w.eval τ*(v.eval τ * out.eval τ +
      (σ 9*σ 10*small.eval τ+(base σ)^5*hi.eval τ)) := by
  intro τ
  have sq : τ 0^2 = -1 := c.sq
  have e₀ := exact_spec133 sq _ chk
  rw [testRow,read_sub,used,composed σ c.ng nd] at e₀
  have pe : (fp133 vv 5).eval τ=(base σ)^5 := by
    rw [←chartE]
    change ((((↑(1:ℤ) * chart σ 13)*chart σ 13)*chart σ 13)*chart σ 13)*chart σ 13=_
    rw [Int.cast_one]
    ring
  have e₁ := sub_eq_zero.mp e₀
  rw [←pe]
  exact e₁

theorem firstLine (c : Base139 O σ) (nd : σ 10≠0)
    (mem : ∀ j, j<16 → normalized σ j∈R)
    {q g lo hi : Form65} (chk : exact133 (testRow q g lo (.mul vv hi) ad vv)=true)
    (l : good131 lo=true) (u : good131 hi=true)
    (row : Fil R (σ 9) (σ 10) 3 3 (q.eval (chart σ))) :
    Err R (σ 9*σ 10) (base σ) (base σ*g.eval (normalized σ)) := by
  let τ := normalized σ
  obtain ⟨v,hv,eq⟩ := row
  have h := interpreted c nd chk
  change q.eval (chart σ)=σ 9*σ 10*(chart σ 13*g.eval τ+
    (σ 9*σ 10*lo.eval τ+(base σ)^5*(chart σ 13*hi.eval τ))) at h
  rw [chartE,eq] at h
  have m : σ 9 * σ 10 ∈ R := R.mul_mem (mem 9 (by decide)) (mem 10 (by decide))
  refine ⟨_, R.sub_mem (R.mul_mem m hv) (permitted mem _ l),_, R.neg_mem (permitted mem _ u),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero c.ng nd)
  unfold τ at h
  linear_combination -h

theorem secondLine (c : Base139 O σ) (nd : σ 10≠0)
    (mem : ∀ j, j<16 → normalized σ j∈R)
    {q g lo hi : Form65} (chk : exact133 (testRow q g lo hi (.mul ad ad) (.lit 1))=true)
    (l : good131 lo=true) (u : good131 hi=true)
    (row : Fil R (σ 9) (σ 10) 3 3 (q.eval (chart σ))) :
    Err R (σ 9*σ 10) (base σ) (base σ*g.eval (normalized σ)) := by
  let τ := normalized σ
  obtain ⟨v,hv,eq⟩ := row
  have h := interpreted c nd chk
  change q.eval (chart σ)=σ 9*σ 10*(σ 9*σ 10)*(((1:ℤ):K)*g.eval τ+
    (σ 9*σ 10*lo.eval τ+(base σ)^5*hi.eval τ)) at h
  rw [Int.cast_one,one_mul,eq] at h
  have m : base σ∈R := by rw [←chartE];exact mem 13 (by decide)
  refine ⟨_, R.mul_mem m (R.sub_mem hv (permitted mem _ l)),_, R.neg_mem (permitted mem _ u),?_⟩
  have nn := mul_ne_zero c.ng nd
  apply mul_left_cancel₀ (mul_ne_zero nn nn)
  unfold τ at h
  linear_combination -(base σ)*h

end Face4o
end QSR.Integration.Ord.AxisField.Lower
