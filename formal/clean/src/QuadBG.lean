import DataBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

namespace QuadBG

structure Slice where
  a : Form65
  b : Form65
  c : Form65

noncomputable def Slice.val (p : Slice) := Form65.add (.add p.a p.b) p.c
noncomputable def Slice.plus (p q : Slice) : Slice :=
  ⟨.add p.a q.a,.add p.b q.b,.add p.c q.c⟩
noncomputable def Slice.times (p q : Slice) : Slice :=
  ⟨.mul p.a q.a,.add (.mul p.a q.b) (.mul q.a p.b),
    .add (.add (.mul p.a q.c) (.mul q.a p.c)) (.mul p.b q.b)⟩
noncomputable def src (j : ℕ) : Slice :=
  if j=10 then ⟨.lit 0,.atom j,.lit 0⟩ else
  if j=11 ∨ j=12 then ⟨.lit 0,.lit 0,.atom j⟩ else ⟨.atom j,.lit 0,.lit 0⟩

noncomputable def cut : Form65 → Slice :=
  @Form65.rec (fun _ => Slice) (fun n => ⟨.lit n,.lit 0,.lit 0⟩)
    src (fun _ _ p q => p.plus q) (fun _ _ p q => p.times q)

structure Setup (O : ValuationSubring K) (σ : ℕ → K) (ω : K) : Prop where
  mem : ∀ j, σ j∈O
  nr : σ 10≠0
  sr : Reduces O (σ 10) 0
  nw : ω≠0
  sw : Reduces O ω 0
  rr : σ 10^2/ω∈O
  ux : σ 11/ω∈O
  uz : σ 12/ω∈O

variable {O : ValuationSubring K} {σ : ℕ → K} {ω : K}
variable {p q : Slice} {x y : K}

structure Sound (O : ValuationSubring K) (σ : ℕ → K) (ω : K) (p : Slice) (x : K) : Prop where
  b : p.b.eval σ / σ 10∈O
  c : p.c.eval σ / ω∈O
  err : Tiny134 O ω (x-p.val.eval σ)

theorem Sound.plus (e : Sound O σ ω p x) (f : Sound O σ ω q y) :
    Sound O σ ω (p.plus q) (x+y) := by
  constructor
  · change (p.b.eval σ+q.b.eval σ)/σ 10∈O
    rw [add_div]
    exact O.add_mem _ _ e.b f.b
  · change (p.c.eval σ+q.c.eval σ)/ω∈O
    rw [add_div]
    exact O.add_mem _ _ e.c f.c
  · have u := e.err.add f.err
    convert u using 1
    simp only [Slice.val,Slice.plus,add_evalHW1j]
    ring

theorem smallBG {x y : K} (ny : y≠0) (sy : Reduces O y 0) (b : x/y∈O) :
    Reduces O x 0 := by
  have s := smulW1f sy b
  rwa [mul_comm y,div_mul_cancel₀ _ ny] at s

theorem Sound.times (s : Setup O σ ω)
    (e : Sound O σ ω p x) (f : Sound O σ ω q y) (iy : y∈O) :
    Sound O σ ω (p.times q) (x*y) := by
  constructor
  · change (p.a.eval σ*q.b.eval σ+q.a.eval σ*p.b.eval σ)/σ 10∈O
    rw [add_div,mul_div_assoc,mul_div_assoc]
    exact O.add_mem _ _ (O.mul_mem _ _ (member131 s.mem _) f.b) (O.mul_mem _ _ (member131 s.mem _) e.b)
  · have bb := O.mul_mem _ _ (O.mul_mem _ _ e.b f.b) s.rr
    rw [div_mul_div_comm,←sq (σ 10),div_mul_div_cancel₀ (pow_ne_zero _ s.nr)] at bb
    change (p.a.eval σ*q.c.eval σ+q.a.eval σ*p.c.eval σ+p.b.eval σ*q.b.eval σ)/ω∈O
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
    exact O.add_mem _ _ (O.add_mem _ _ (O.mul_mem _ _ (member131 s.mem _) f.c)
      (O.mul_mem _ _ (member131 s.mem _) e.c)) bb
  · have u := (e.err.mul iy).add (f.err.mul (member131 s.mem p.val))
    have cb := weighted e.c (smallBG s.nr s.sr f.b)
    have bc := weighted f.c (smallBG s.nr s.sr e.b)
    have cc := weighted e.c (smallBG s.nw s.sw f.c)
    convert ((u.add cb).add bc).add cc using 1
    simp only [Slice.val,Slice.times,add_evalHW1j,mul_evalHW1j]
    ring

theorem Setup.sound (s : Setup O σ ω) (p : Form65) :
    Sound O σ ω (cut p) (p.eval σ) := by
  induction p with
  | lit z =>
    change Sound O σ ω ⟨.lit z,.lit 0,.lit 0⟩ (z:K)
    constructor <;> simp only [Slice.val,lit_evalHW1j,add_evalHW1j,Int.cast_zero,add_zero,sub_self,zero_div]
    · exact O.zero_mem
    · exact O.zero_mem
    · exact Tiny134.zero140 _ _
  | atom j =>
    change Sound O σ ω (src j) (σ j)
    unfold src
    split_ifs with r h
    · subst j
      constructor <;> simp only [Slice.val,lit_evalHW1j,atom_evalHW1j,add_evalHW1j,Int.cast_zero,zero_add,
        add_zero,sub_self,zero_div,div_self s.nr]
      · exact O.one_mem
      · exact O.zero_mem
      · exact Tiny134.zero140 _ _
    · constructor <;> simp only [Slice.val,lit_evalHW1j,atom_evalHW1j,add_evalHW1j,Int.cast_zero,zero_add,
        add_zero,sub_self,zero_div]
      · exact O.zero_mem
      · rcases h with rfl|rfl
        · exact s.ux
        · exact s.uz
      · exact Tiny134.zero140 _ _
    · constructor <;> simp only [Slice.val,lit_evalHW1j,atom_evalHW1j,add_evalHW1j,Int.cast_zero,zero_add,
        add_zero,sub_self,zero_div]
      · exact O.zero_mem
      · exact O.zero_mem
      · exact Tiny134.zero140 _ _
  | add _ _ e f => exact e.plus f
  | mul _ q e f => exact e.times s f (member131 s.mem q)

theorem Setup.exact (s : Setup O σ ω) {p : Form65}
    (test : zeroCheck (cut p).val.code=true) : Tiny134 O ω (p.eval σ) := by
  have u := (s.sound p).err
  rwa [exactBB test σ,sub_zero] at u

end QuadBG

end QSR.Integration.Ord.AxisField.Lower.OriginAS
