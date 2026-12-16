import EarlyW0l
import ScaleW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

noncomputable def coefficientW0l (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  let a : ℂ := m.a
  let c : ℂ := (m.a:ℂ)*(m.b:ℂ)
  4*a^2*(r.p₂ 0:ℂ) + 4*a^2 - a*c*(m.lam:ℂ) - 2*c*(r.p₂ 2:ℂ)

theorem liftW0l (g : PeakDataW0l h O η R) {z : ResidueField O} (hz : Reduces O (η*V76 h) z)
    (q : z^2= -4*(putConstant g.co (m.a:ℂ))^2*(R+1)^2) :
    ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ putConstant g.co C*(R+1)=z ∧
      offsetW1j h C∈intrinsic h ∧ Reduces O (η*offsetW1j h C) 0 := by
  let co := g.co
  have lift : ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ putConstant co C*(R+1) = z := by
    obtain ⟨C,hC⟩ := IsAlgClosed.exists_pow_nat_eq (-4*(m.a:ℂ)^2) (n:=2) (by decide)
    have eq : (putConstant co C*(R+1))^2 = z^2 := by
      rw [mul_pow,← map_pow,hC,map_mul,map_neg,map_ofNat,map_pow]
      exact q.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨C,hC,e⟩
    · exact ⟨-C,by rw [neg_sq,hC],by rw [map_neg,neg_mul,e,neg_neg]⟩
  obtain ⟨C,hC,red⟩ := lift
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mk := l (first_coords h).1
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mv : V76 h ∈ intrinsic h := mul_mem (pow_mem mk 2) (mem74 h).1
  have ma : realInclusion m.a ∈ intrinsic h := (intrinsic h).algebraMap_mem _
  refine ⟨C,hC,red,sub_mem (sub_mem mv (mul_mem ((intrinsic h).algebraMap_mem C)
    (sub_mem mx mw))) (mul_mem (pow_mem ma 2) (pow_mem (inv_mem mk) 2)),?_⟩
  have hx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  have hc := co.specialize C
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  unfold offsetW1j
  convert (hz.sub (hc.mul (hx.sub g.bw))).sub (g.te.mul ((ha.pow 2).mul (g.st.pow 2))) using 1
  · ring
  · linear_combination red

theorem upperW0l (g : PeakDataW0l h O η R) {L : K} (mL : L∈intrinsic h)
    (tiny : Reduces O (η*L) 0) (nl : L≠0) {y : ResidueField O} (dy : Reduces O (η*δ L/L) y) :
    PosIW1i (R-y) := by
  have ne := g.ne
  have q : Reduces O (η*δ (η*L)/(η*L)) (-R+y) := by
    convert g.de.add dy using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  have z := g.strict _ (mul_mem g.me mL) (mul_ne_zero ne nl) tiny _ q
  rwa [show -(-R+y)=R-y by ring] at z

theorem stopLargeW0l {F : Type} [Field F] [CharZero F] {x y C Q a : F}
    (nc : C≠0) (px : PosIW1i x) (py : PosIW1i (y-(2-x))) (pz : PosIW1i (x-y))
    (p : C*(x+1)*(-6*x*(x+2)*1 - 2*(x+4)*y + 4*(y*(y+x))) - x*0*(x*Q+8*a^2)=0) : False := by
  obtain ⟨u,pu,eu⟩ := px
  obtain ⟨v,pv,ev⟩ := py
  obtain ⟨w,pw,ew⟩ := pz
  have h1 : x+1≠0 := by
    rw [eu]
    exact_mod_cast (show u+1≠0 by positivity)
  have h2 : 3*x+2*y≠0 := by
    have q : 3*x+2*y = ((u+2*v+4:ℚ):F) := by
      push_cast
      linear_combination eu + 2*ev
    rw [q]
    exact Rat.cast_ne_zero.mpr (by positivity)
  have h3 : y-x-2≠0 := by
    have q : y-x-2 = ((-(w+2):ℚ):F) := by
      push_cast
      linear_combination -ew
    rw [q]
    exact Rat.cast_ne_zero.mpr (by exact neg_ne_zero.mpr (by positivity))
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:F)≠0) nc) h1) h2) h3
  linear_combination p

end QSR.Integration.Ord.AxisField.Lower
