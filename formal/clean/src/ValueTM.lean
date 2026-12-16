import ReadingTM
import FormulaTM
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





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem read_expr {σ : ℕ → K} {τ : ℕ → ResidueField O} (z : Expr68)
    (q : ∀ i, Reduces O (σ i) (τ i)) : Reduces O (z.read σ) (z.read τ) := by
  induction z with
  | atom i => exact q i
  | lit n => exact num O n
  | neg _ a => exact a.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

theorem seed_rd (O : ValuationSubring K) (i : ℕ) :
    Reduces O (seed K i) (seed (ResidueField O) i) := by
  induction i with
  | zero => exact (Reduces.one O).neg
  | succ i ih => exact (num O (i+1)).neg.mul ih

section
variable {F : Type} [Field F]

noncomputable def wave (a b x : F) (i : ℕ) : F :=
  @Nat.rec (fun _ => F) x (fun j y =>
    (2-(↑(j+1):F))*y-(↑(j+1):F)*seed F j*(a*b)) i

noncomputable def hold (t : F) (i : ℕ) : F := if i=0 then t else 0

theorem wave_succ (a b x : F) (j : ℕ) :
    wave a b x (j+1)=(2-(↑(j+1):F))*wave a b x j-(↑(j+1):F)*seed F j*(a*b) := rfl

theorem wave_one (a b x : F) : wave a b x 1=x+a*b := by
  rw [wave_succ a b x 0,show wave a b x 0=x by rfl,show seed F 0= -1 by rfl]
  norm_num <;> ring

theorem wave_two (a b x : F) : wave a b x 2= -2*(a*b) := by
  rw [wave_succ a b x 1,show seed F 1= -((1:ℕ):F)*(-1) by rfl]
  norm_num <;> ring

end

variable {t : ResidueField O}

theorem Site.drift_rd (s : Site h r O χ) :
    Reduces O (drift h) (putConstant s.co (m.a:ℂ)*putConstant s.co (m.b:ℂ)) := by
  have c := s.co.shift (c:=(m.a:ℂ)*(m.b:ℂ)) (x:=drift h) (by
    rw [map_mul]
    exact tiny_quotient s.clock.se s.clock.ne (by decide : 0<2) s.driftbound)
  rw [map_mul] at c
  exact c

theorem Site.hold (s : Site h r O χ) (r0 : Reduces O (rawT h 0) t) (i : ℕ) :
    Reduces O (rawT h i) (CommonTM.hold t i) := by
  induction i with
  | zero => exact r0
  | succ i hi =>
    rw [shiftT]
    have q := (s.clock.still _ (s.t_mem i).1 (s.t_mem i).2).sub
      (((num O i).mul s.clock.de).mul hi)
    cases i with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero] at q ⊢
      exact q
    | succ i =>
      rw [show CommonTM.hold t (i+1)=0 by rfl,mul_zero,sub_zero] at q
      exact q

theorem Site.wave (s : Site h r O χ) (r0 : Reduces O (corrX h 0) v) (i : ℕ) :
    Reduces O (corrX h i) (CommonTM.wave (putConstant s.co (m.a:ℂ))
      (putConstant s.co (m.b:ℂ)) v i) := by
  induction i with
  | zero => exact r0
  | succ i hi =>
    rw [s.ladder]
    have q := ((s.clock.still _ (s.cx_mem i) (as_member hi)).add
      ((((num O 2).sub (num O (i+1))).mul s.clock.de).mul hi)).sub
        (((num O (i+1)).mul (seed_rd O i)).mul s.drift_rd)
    rw [zero_add,mul_one,Nat.cast_ofNat] at q
    exact q

theorem Site.uread (s : Site h r O χ) (u0 : corrU h χ∈O)
    (r0 : Reduces O (corrX h 0) v) :
    Reduces O (corrU h χ) (putConstant s.co χ*
      (v+putConstant s.co (m.a:ℂ)*putConstant s.co (m.b:ℂ))) := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  obtain ⟨c,w⟩ := EqualAD.datum _ u0
  have q := (s.clock.still _ s.cu_mem u0).add (((num O 2).mul s.clock.de).mul w)
  rw [Nat.cast_ofNat,←act,s.lift] at q
  have g := q.unique (((num O 2).mul (s.drift_rd.add r0)).mul s.ru)
  rw [Nat.cast_ofNat] at g
  convert w using 1
  linear_combination -(1/2)*g

noncomputable def surface (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining) (χ : ℂ)
    (x t : ResidueField O) (i : ℕ) : ResidueField O :=
  let a := putConstant co (m.a:ℂ)
  let b := putConstant co (m.b:ℂ)
  if i=0 then 0 else if i=1 then putConstant co χ*(x+a*b)
  else if i≤16 then putConstant co (CommonTF.coeff m r i) else
  if i=17 then putConstant co χ else if i≤23 then wave a b x (i-18)
  else hold t (i-24)

theorem Site.surf (s : Site h r O χ) (rows : FieldRows h r)
    (r0 : Reduces O (corrX h 0) v) (t0 : Reduces O (rawT h 0) t)
    (i : ℕ) : Reduces O (secondSlots h r χ i) (surface s.co m r χ v t i) := by
  unfold secondSlots slots surface
  dsimp only
  split_ifs
  · exact s.clock.se
  · exact s.uread (s.low rows).2 r0
  · exact s.co.specialize _
  · exact s.co.specialize _
  · exact s.wave r0 _
  exact s.hold t0 _

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
