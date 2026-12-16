import RemainderBH
import StartBK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


noncomputable def half (σ : ℕ → K) := 2*σ 2*σ 14
noncomputable def rad (σ : ℕ → K) := σ 10 / half σ
noncomputable def slope (σ : ℕ → K) := σ 9*σ 14/(σ 10)^2
noncomputable def projP (σ : ℕ → K) :=
  (σ 0*σ 2*σ 14*σ 13/σ 10-(1-4*slope σ)/2-4*σ 10*slope σ)/σ 10^2
noncomputable def projZ (σ : ℕ → K) :=
  (σ 12/σ 10^2-2*slope σ+4*σ 10*slope σ^2+
    10*σ 10*slope σ*(1-4*slope σ)*σ 1/σ 14)/σ 10^2
noncomputable def projY (σ : ℕ → K) :=
  (σ 11/σ 10^2+1+8*slope σ-32*σ 10*slope σ^2)/σ 10^2

noncomputable def decode (σ : ℕ → K) (j : ℕ) : K :=
  if j=9 then slope σ
  else if j=10 then rad σ
  else if j=11 then projY σ
  else if j=12 then projZ σ
  else if j=13 then projP σ
  else σ j / (rad σ)^wt j

theorem decode_common (σ : ℕ → K) (j : ℕ) (l : wt j=0) : decode σ j=σ j := by
  unfold decode
  have e : j≠9 ∧ j≠10 ∧ j≠11 ∧ j≠12 ∧ j≠13 := by
    unfold wt at l
    split_ifs at l <;> omega
  simp only [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,if_false,l,pow_zero,div_one]

theorem dc0 (σ : ℕ → K) : decode σ 0=σ 0 := decode_common σ 0 (by decide)

theorem dc1 (σ : ℕ → K) : decode σ 1=σ 1 := decode_common σ 1 (by decide)

theorem dc2 (σ : ℕ → K) : decode σ 2=σ 2 := decode_common σ 2 (by decide)

theorem dc4 (σ : ℕ → K) : decode σ 4=σ 4 := decode_common σ 4 (by decide)

theorem dc14 (σ : ℕ → K) : decode σ 14=σ 14 := decode_common σ 14 (by decide)

theorem dc9 (σ : ℕ → K) : decode σ 9=slope σ := rfl

theorem dc10 (σ : ℕ → K) : decode σ 10=rad σ := rfl

theorem dc11 (σ : ℕ → K) : decode σ 11=projY σ := rfl

theorem dc12 (σ : ℕ → K) : decode σ 12=projZ σ := rfl

theorem dc13 (σ : ℕ → K) : decode σ 13=projP σ := rfl

theorem dcRest (σ : ℕ → K) (j : ℕ) (h : 15≤j) (k : j≤17) :
    decode σ j=σ j/(rad σ)^2 := by
  interval_cases j <;> rfl

theorem halfNZ (a : σ 2≠0) (t : σ 14≠0) : half σ≠0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) a) t


theorem lane9 (v : ℕ → K) : (inflate v 9)*v 14=(v 10*half v)^2*v 9 := by
  norm_num only [inflate,Triple.val,wt,lane,width,half,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,powHW1j_eval,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    or_true,true_or,or_false,false_or,if_true,if_false]
  ring

theorem lane10 (v : ℕ → K) : inflate v 10=v 10*half v := by
  norm_num only [inflate,Triple.val,wt,lane,width,half,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,powHW1j_eval,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    or_true,true_or,or_false,false_or,if_true,if_false]
  ring

theorem lane11 (v : ℕ → K) : inflate v 11=(v 10*half v)^2*(-1-8*v 9+32*(v 10*half v)*v 9^2+(v 10*half v)^2*v 11) := by
  norm_num only [inflate,Triple.val,wt,lane,width,half,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,powHW1j_eval,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    or_true,true_or,or_false,false_or,if_true,if_false]
  ring

theorem lane12 (v : ℕ → K) : inflate v 12*v 14=(v 10*half v)^2*((2*v 9-4*(v 10*half v)*v 9^2+(v 10*half v)^2*v 12)*v 14-10*(v 10*half v)*v 9*(1-4*v 9)*v 1) := by
  norm_num only [inflate,Triple.val,wt,lane,width,half,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,powHW1j_eval,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    or_true,true_or,or_false,false_or,if_true,if_false]
  ring

theorem lane13 (v : ℕ → K) : inflate v 13=v 10*(-v 0)*(1-4*v 9+8*(v 10*half v)*v 9+2*(v 10*half v)^2*v 13) := by
  norm_num only [inflate,Triple.val,wt,lane,width,half,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,
    atom_evalHW1j,powHW1j_eval,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    or_true,true_or,or_false,false_or,if_true,if_false]
  ring
 
theorem widthBack (σ : ℕ → K) (a : σ 2≠0) (t : σ 14≠0) :
    decode σ 10*half (decode σ)=σ 10 := by
  have h : half (decode σ)=half σ := by rw [half,dc2,dc14]; rfl
  rw [h,dc10,rad,div_mul_cancel₀ _ (halfNZ a t)]

theorem recover (σ : ℕ → K) (nr : σ 10≠0) (a : σ 2≠0) (t : σ 14≠0)
    (i : σ 0^2= -1) : σ=inflate (decode σ) := by
  funext j
  by_cases dj : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13

  · have w := widthBack σ a t
    have n2 := pow_ne_zero 2 nr
    rcases dj with rfl|rfl|rfl|rfl|rfl
    · apply mul_right_cancel₀ t
      rw [←dc14 σ,lane9,w,dc9,dc14,slope,mul_div_cancel₀ _ n2]
    · rw [lane10,w]
    · rw [lane11,w,dc9,dc11,projY,mul_div_cancel₀ _ n2]
      rw [show -1-8*slope σ+32*σ 10*slope σ^2+
        (σ 11/σ 10^2+1+8*slope σ-32*σ 10*slope σ^2)=σ 11/σ 10^2 by ring,
        mul_div_cancel₀ _ n2]
    · apply mul_right_cancel₀ t
      rw [←dc14 σ,lane12,w,dc9,dc12,dc14,dc1,projZ,mul_div_cancel₀ _ n2]
      generalize slope σ = A
      simp only [mul_add,add_mul,sub_mul,mul_sub,div_mul_cancel₀ _ t,mul_div_cancel₀ _ n2]
      linear_combination -(σ 14)*(mul_div_cancel₀ (σ 12) n2)
    · rw [lane13,w,dc0,dc9,dc13,projP]
      rw [show (2:K)*σ 10^2=2*(σ 10^2) from rfl,mul_assoc 2 (σ 10^2),mul_div_cancel₀ _ n2]
      generalize slope σ=A
      rw [show (1:K)-4*A+8*σ 10*A+2*(σ 0*σ 2*σ 14*σ 13/σ 10-(1-4*A)/2-4*σ 10*A)
        = 2*(σ 0*σ 2*σ 14*σ 13/σ 10) by ring]
      rw [dc10,rad,half]
      field_simp
      ring_nf
      simp [i]

  · have e : lane j=⟨.atom j,.lit 0,.lit 0⟩ ∧ decode σ j=σ j/(rad σ)^wt j := by
      unfold lane decode
      split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega
    rw [inflate,e.1,Triple.val,dc10]
    simp only [lit_evalHW1j,atom_evalHW1j,Int.cast_zero,mul_zero,add_zero,e.2]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (show rad σ≠0 from div_ne_zero nr (halfNZ a t)))]

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
