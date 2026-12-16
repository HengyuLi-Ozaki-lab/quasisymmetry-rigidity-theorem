import BodyCurl
import BodyMixedField

/-! Closed magnetic layers. Keep the spin and velocity as independent inputs
until the last substitution. This avoids expanding the density inverse repeatedly. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

def lin (p : AtPoint) (q : Cubic.Params) := -(2*p.t+keyValue p.c p.M p.t q.p)/2
def I20 (p : AtPoint) (q : Cubic.Params) := q.p + lin p q * ((-1/p.c)/2)
def I22 (p : AtPoint) (q : Cubic.Params) := p.c^2*(q.p-2) + lin p q * (-p.c/2)

def mag (p : AtPoint) (q : Cubic.Params) (V J : Jets) : Jets :=
  let r := I20 p q
  let s := I22 p q
  let a := V 1 0 + J 1 0 + scale 2 eT
  let b := V 1 1 + J 1 1
  let A := V 2 0 + J 2 0 + V 1 0 + a + scale r eT
  let B := V 2 1 + J 2 1 + V 1 1 + b
  let C := V 2 2 + J 2 2 + scale s eT
  fun n i =>
    match n,i with
    | 0,0 => eT
    | 1,0 => a
    | 1,1 => b
    | 2,0 => A
    | 2,1 => B
    | 2,2 => C
    | 3,0 => V 3 0 + J 3 0 + V 2 0 + A + scale (q.a+r) (V 1 0) + scale q.A eT - scale q.a a
    | 3,1 => V 3 1 + J 3 1 + V 2 1 + B + scale (q.a+r) (V 1 1) +
         scale q.b (V 1 0) + scale q.B eT - scale q.a b - scale q.b a
    | 3,2 => V 3 2 + J 3 2 + V 2 2 + C + scale (q.d+s) (V 1 0) +
         scale q.b (V 1 1) + scale q.C eT - scale q.d a - scale q.b b
    | 3,3 => V 3 3 + J 3 3 + scale (q.d+s) (V 1 1) + scale q.D eT - scale q.d b
    | _,_ => 0

theorem mag_out (p : AtPoint) (q : Cubic.Params) (V J : Jets) (n i : ℕ) (h : n < i) :
    mag p q V J n i = 0 := by
  dsimp only [mag]
  split <;> first | rfl | omega

variable (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
  (a : Data3 p q w)

include a in
set_option maxHeartbeats 4500000 in
theorem mag_ok (V J : Jets) (eV : V 0 0 = eT) (oV : ∀ n j, n < j → V n j = 0)
    (oj : J 0 0 = 0) (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : j ≤ n) :
    conv scale (mass w l) (mag p q V J) n j =
      conv scale (fluxI w l) V n j + J n j := by
  have P : w.p₂ = ![q.p, 0, p.c^2*(q.p-2)] := by
    funext i; fin_cases i
    · exact a.p0
    · exact a.p1
    · exact a.p2
  have H : w.m₂ = ![q.a, q.b, q.d] := by
    funext i; fin_cases i
    · exact a.m0
    · exact a.m1
    · exact a.m2
  have A : w.f₃ = ![q.A,q.B,q.C,q.D] := by
    funext i; fin_cases i
    · exact a.f0
    · exact a.f1
    · exact a.f2
    · exact a.f3
  interval_cases n <;> interval_cases j
  all_goals
    norm_num [conv,Finset.sum_range_succ,mass,fluxI,density,current,form,term,ψ,c₁,
      H,P,A,a.a,a.b,a.lam,a.key,mag,I20,I22,lin,scale,eV,oj,eT,
      oV 0 1 (by decide),oV 0 2 (by decide),oV 0 3 (by decide),oV 1 2 (by decide),
      oV 1 3 (by decide),oV 2 3 (by decide)]
  all_goals ext <;> simp <;> ring

include a in
theorem mag_eq (F V : Jets) (eV : V 0 0 = eT) (oV : ∀ n j, n < j → V n j = 0)
    (oF : ∀ n j, n < j → F n j = 0) (n : ℕ) (hn : n ≤ 3) (j : ℕ) :
    field3 w (num p w l F V) n j = mag p q V (p.spin F) n j := by
  let G := field3 w (num p w l F V)
  let Z := mag p q V (p.spin F)
  have out : ∀ n, n ≤ 3 → ∀ j, n < j → G n j = 0 :=
    field3_num_support p w l F V (fun n _ => oF n) (fun n _ => oV n)
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hj : j ≤ n
    · have eq : conv scale (mass w l) G n j = conv scale (mass w l) Z n j := by
        unfold G; rw [field3_eq w l _ n hn]
        exact (mag_ok p q w l a V (p.spin F) eV oV (by simp [AtPoint.spin,
          oF 0 1 (by decide),scale]) n hn j hj).symm
      by_cases zn : n = 0
      · subst n
        obtain rfl : j = 0 := by omega
        simpa [conv,mixed_mass_axis,scale,Prod.ext_iff] using eq
      have low : Below G Z n := ⟨fun i h => ih i h (by omega),
        fun k hk => out _ (by decide) k (Nat.pos_of_ne_zero hk)⟩
      have v := conv_split scale (by simp [scale]) (by simp [scale]) (Nat.pos_of_ne_zero zn)
        (mixed_mass_below (w:=w) (l:=l) n) low j
      have one (z : Triple) : scale 1 z = z := by simp [scale]
      rw [eq,sub_self,sub_self,mixed_mass_axis,one] at v
      simpa [scale,sub_eq_zero,Prod.ext_iff] using v.symm
    · rw [mag_out _ _ _ _ n j (by omega)]
      exact out _ hn _ (by omega)

end QSR.Integration.Ord.Lead.Perm.Body
