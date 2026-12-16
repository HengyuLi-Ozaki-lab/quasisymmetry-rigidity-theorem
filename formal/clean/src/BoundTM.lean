import FullTL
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
namespace CommonTM
open FaceZ





open CommonTA
variable {s t : K} {σ : ℕ → K} {q : Bool}
theorem small (g : Box O s t q σ) (n a b : ℕ) (c : ℤ)
    (u : under q (a+1) b n=true) : s^a*t^b*((c:K)*PackT.value σ n)∈O := by
  unfold CommonTA.under at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨sm,lb⟩ := u
  have la := Nat.le_of_lt_succ sm
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring c) (g.mono n)
  have f := O.toSubring.mul_mem
    (O.pow_mem (as_member g.sm) (a-totalWeight degree n 62))
    (O.pow_mem g.tm (b-totalWeight (tilt q) n 62))
  convert O.toSubring.mul_mem f v using 1
  calc
    _ = (s^(a-totalWeight degree n 62)*s^totalWeight degree n 62)*(t^(b-totalWeight (tilt q) n 62)*t^totalWeight (tilt q) n 62)*
          ((c:K)*PackT.value σ n) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel la,Nat.sub_add_cancel lb]
    _ = _ := by ring

theorem packed (g : Box O s t q σ) (a b : ℕ) (p : Raw)
    (u : allSmall q (a+1) b p = true) : s^a*t^b*p.meaning σ∈O := by
  induction p with
  | nil =>
    change s^a*t^b*(0:K)∈O
    rw [mul_zero]
    exact O.zero_mem
  | node n c p ih =>
    change (under q (a+1) b n && allSmall q (a+1) b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    exact O.toSubring.add_mem (small g n a b c l) (ih r)

theorem transfer (g : Box O s t q σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : test q (a+1) b p = true) : s^a*t^b*v∈O := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  change allSmall q (a+1+p.d) (b+center q*p.d) p.p=true at all
  rw [show a+1+p.d=a+p.d+1 by omega] at all
  have f := packed g (a+p.d) (b+center q*p.d) p.p all
  rw [eq] at f
  have z := O.toSubring.mul_mem f (O.toSubring.mul_mem (O.pow_mem g.unit p.d) inv)
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have ht := right_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have hi := right_ne_zero_of_mul g.nz
  convert z using 1
  rw [pow_add,pow_add,pow_mul,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  rw [mul_pow,mul_pow]
  ring




open CommonTL
variable {E : K}

theorem measured (g : Spot h O E) (ne : E≠0) (r : Remaining)
    {z : Expr68} {v : PackT.Data}
    {n a b : ℕ} (wt : CommonTK.weights ord z=⟨true,n+a,0⟩)
    (ev : Correct (symbolW0q h r) 0 v)
    (low : CommonTA.test true (n+1) b ((runCode (z.term src)).plus v.neg)=true) :
    z.read (inputs h r E)/E^a∈O := by
  have c := (runCode_spec h r (z.term src)).plus ev.neg
  rw [neg_zero,add_zero] at c
  have p := transfer (g.box r) c low
  rw [one_pow,mul_one] at p
  have w := CommonTL.project h r E ord src z
  rw [wt] at w
  have m : z.read (inputs h r E) = E^(n+a)*readW0q h r (z.term src) := w rfl
  rw [m,pow_add,mul_comm (E^n),mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero a ne)]
  exact p

theorem measuredR (g : Spot h O E) (ne : E≠0) (r : Remaining) (rows : FieldRows h r) :
    mainR.read (inputs h r E)/E^4∈O :=
  measured (a:=4) (n:=2) g ne r wtR (fullR_ok r rows) lowR

theorem measuredH (g : Spot h O E) (ne : E≠0) (r : Remaining) (rows : FieldRows h r) :
    mainH.read (inputs h r E)/E^3∈O :=
  measured (a:=3) (n:=2) g ne r wtH (fullH_ok r rows) lowH

theorem measuredF (g : Spot h O E) (ne : E≠0) (r : Remaining) (rows : FieldRows h r) :
    mainF.read (inputs h r E)/E^3∈O :=
  measured (a:=3) (n:=4) g ne r wtF (fullF_ok r rows) lowF

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
