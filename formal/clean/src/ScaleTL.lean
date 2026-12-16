import GradeTK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTL
open FaceZ





open CommonTK (Order OrdPlus OrdMul OrdPow weights)
variable {E η ρ x y : K} {d j Z T : ResidueField O}

noncomputable def pt (h : Ready u m) (r : Remaining) (E : K) (q : ℕ → Order)
    (τ : ℕ → Term55) (i : ℕ) := E^(q i).x*readW0q h r (τ i)

def Matches (E : K) (q : Order) (x y : K) : Prop :=
  q.ok=true → x=E^q.x*y

variable {a b : Order} {x' y' : K}

theorem Matches.add (v : Matches E a x y) (w : Matches E b x' y') :
    Matches E (OrdPlus a b) (x+x') (y+y') := by
  intro ok
  simp only [OrdPlus,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ua,vb⟩,ex⟩,_⟩ := ok
  change x+x'=E^a.x*(y+y')
  rw [mul_add,v ua,w vb,ex]

theorem Matches.mul (v : Matches E a x y) (w : Matches E b x' y') :
    Matches E (OrdMul a b) (x*x') (y*y') := by
  intro ok
  obtain ⟨ua,vb⟩ := Bool.and_eq_true_iff.mp ok
  change x*x'=E^(a.x+b.x)*(y*y')
  rw [v ua,w vb,pow_add]
  ring

theorem Matches.neg (v : Matches E a x y) : Matches E a (-x) (-y) := by
  intro ok
  rw [v ok,mul_neg]

theorem Matches.pow (v : Matches E a x y) (n : ℕ) : Matches E (OrdPow a n) (x^n) (y^n) := by
  intro ok
  change x^n=E^(a.x*n)*y^n
  rw [pow_mul,v ok,mul_pow]

theorem project (h : Ready u m) (r : Remaining) (E : K) (q : ℕ → Order) (τ : ℕ → Term55)
    (z : Expr68) : Matches E (weights q z) (z.read (pt h r E q τ)) (readW0q h r (z.term τ)) := by
  induction z with
  | atom i => exact fun _ => rfl
  | lit n =>
    intro _
    change (n:K)=E^0*n
    rw [pow_zero,one_mul]
  | neg _ ih => exact ih.neg
  | add _ _ p f => exact p.add f
  | mul _ _ p f => exact p.mul f
  | pow _ n p => exact p.pow n

structure Spot (h : Ready u m) (O : ValuationSubring K) (E : K) : Prop where
  box : ∀ r : Remaining, CommonTA.Box O E 1 true (symbolW0q h r)

theorem locate (g : ClockW0j h O η 1)
    (rw : Reduces O (η*W h) (-1)) (rz : Reduces O (X h/k h) Z) (nz : Z≠0)
    (rt : Reduces O ((k h)⁻¹*torque h) T)
    (part : E*W h=1) : Spot h O E := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nx := right_ne_zero_of_mul_eq_one g.one
  have eq : η*(X h/k h)=(k h)⁻¹ := by rw [←mul_div_assoc,g.one,one_div]
  have nw := right_ne_zero_of_mul_eq_one part
  have ne := left_ne_zero_of_mul_eq_one part
  have nη := g.ne
  have rk := (Reduces.one O).div rz nz
  have rm := (Reduces.one O).div rw (neg_ne_zero.mpr one_ne_zero)
  have rm' : E/η∈O := by
    convert as_member rm using 1
    rw [←part]
    field_simp <;> ring
  have z := smulW1f g.te rm'
  rw [mul_div_cancel₀ _ nη] at z
  have re : η/E∈O := by
    rw [show η/E=η*W h by rw [div_eq_iff ne,mul_assoc,mul_comm (W h),part,mul_one]]
    exact as_member rw
  constructor
  intro r
  have b := CommonTA.physical (q:=true) r g (as_member rw) g.te
    (as_member rz) (div_ne_zero nx nk) (by
      rw [show CommonTA.center true=1 by rfl,pow_one,eq,inv_mul_cancel₀ nk]) (by
      rw [show CommonTA.grad true=0 by rfl,pow_zero,mul_one]) (by
      rw [eq];exact as_member rt)
  refine ⟨g.co,z,O.one_mem,?_,by rw [one_pow,mul_one];exact mul_ne_zero ne (basis_ne h r),?_⟩
  · have hb := basis_ne h r
    convert O.toSubring.mul_mem b.unit (O.toSubring.mul_mem re (as_member rz)) using 1
    rw [show CommonTA.center true=1 by rfl]
    field_simp <;> ring
  intro i hi
  convert O.toSubring.mul_mem (b.bounds i hi)
    (O.toSubring.mul_mem (O.pow_mem rm' (CommonTA.degree i))
      (O.pow_mem (as_member rk) (CommonTA.tilt true i))) using 1
  simp only [one_pow,mul_one,div_pow]
  field_simp <;> ring

theorem Spot.read (g : Spot h O E) (r : Remaining)
    {q : ℕ → Order} {τ : ℕ → Term55} {z : Expr68} {v : PackT.Data}
    {n a b : ℕ} (wt : weights q z=⟨true,n+a,0⟩)
    (ev : Correct (symbolW0q h r) 0 v)
    (small : CommonTA.test true n b ((runCode (z.term τ)).plus v.neg)=true) :
    Reduces O (E^n*readW0q h r (z.term τ)) 0 ∧
      z.read (pt h r E q τ)=E^(n+a)*readW0q h r (z.term τ) := by
  have c := (runCode_spec h r (z.term τ)).plus ev.neg
  rw [neg_zero,add_zero] at c
  have p := (g.box r).transfer c small
  rw [one_pow,mul_one] at p
  have w := project h r E q τ z
  rw [wt] at w
  exact ⟨p,w rfl⟩

theorem rate {n a : ℕ} (g : Reduces O (E/ρ) j)
    (z : Reduces O (E^n*y) 0 ∧ x=E^(n+(a+1))*y) (sm : E∈O) :
    Reduces O (x/ρ) 0 := by
  rw [z.2,pow_add,pow_succ]
  convert smulW1f z.1 (O.toSubring.mul_mem (O.pow_mem sm a) (as_member g)) using 1
  ring

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
