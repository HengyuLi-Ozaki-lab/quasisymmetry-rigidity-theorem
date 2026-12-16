import Checks134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {σ : ℕ → K} {s : K}

theorem transfer134 (co : ConstantsIn O) (c : Center134 O σ s) (p full : Form65)
    (zero : full.eval (extend133 h r σ)=0) (small : smallSlots133 p = true)
    (ok : check134 3 (.add full (.mul (.lit (-1)) p)) = true) :
    Tiny134 O (σ 1^3*s) (p.eval σ) := by
  let e : Center134 O (extend133 h r σ) s :=
    ⟨extend_mem133 h r co σ c.mem,c.sq,c.ng,c.sg,c.sa,c.sx,c.sz,c.ix,c.iz⟩
  have eq := e.sound ok
  change Tiny134 O (σ 1^3*s) (full.eval (extend133 h r σ) +
    ((-1:ℤ):K)*p.eval (extend133 h r σ)) at eq
  rw [zero,zero_add,Int.cast_neg,Int.cast_one,neg_one_mul,restrict133 h r σ p small] at eq
  unfold Tiny134 at *
  rw [neg_div] at eq
  simpa only [neg_neg,neg_zero] using eq.neg

theorem three_rows134 (co : ConstantsIn O) (c : Center134 O σ s) (rows : FieldRows h r)
    (na : σ 2 ≠ 0) (nA : σ 9 ≠ 0) (nd : σ 10 ≠ 0) (nz : σ 13 ≠ 0)
    (law : ∀ j, (L133 j).eval (extend133 h r σ) =
      t133.eval (extend133 h r σ)^hd133 j*actual132 h r j) :
    Tiny134 O (σ 1^3*s) (rowP131.eval σ) ∧ Tiny134 O (σ 1^3*s) (rowM131.eval σ) ∧
    Tiny134 O (σ 1^3*s) (rowN131.eval σ) := by
  obtain ⟨p,m,n⟩ := vanish132 h r rows
  let ξ := extend133 h r σ
  have k := nzMultiplier133 (σ:=ξ) c.sq c.ng na nA nd nz
  have zp := lift133 h r (σ:=ξ) c.sq jetP132 scaleP133 fullP133 law p
    (k 2 3 0 3 false (by decide)) compareP133
  have zm := lift133 h r (σ:=ξ) c.sq jetH132 scaleH133 fullH133 law m
    (k 4 4 1 4 true (by decide)) compareH133
  have zn := lift133 h r (σ:=ξ) c.sq jetG132 scaleG133 fullG133 law n
    (k 2 5 1 6 false (by decide)) compareG133
  exact ⟨transfer134 h r co c _ _ zp (by decide +kernel) checkP134,
    transfer134 h r co c _ _ zm (by decide +kernel) checkM134,
    transfer134 h r co c _ _ zn (by decide +kernel) checkN134⟩

end QSR.Integration.Ord.AxisField.Lower
