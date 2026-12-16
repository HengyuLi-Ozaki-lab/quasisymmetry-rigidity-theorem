import Assembly140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

def Corrected141 (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  let s := 4*σ 13*σ 9
  Bound139 O σ s ∧
    Tiny134 O s (varU139.eval σ - (varX139.eval σ - 5*varR139.eval σ)) ∧
    Tiny134 O s (varF139.eval σ - (-2*varB139.eval σ - varR139.eval σ)) ∧
    Tiny134 O s (varL139.eval σ - (5*varR139.eval σ + varX139.eval σ +
      varB139.eval σ - varJ139.eval σ))

theorem move141 (mk : x/s ∈ O) (big : ¬ Tiny134 O s x) (m : x/t ∈ O) : s/t ∈ O := by
  have t₀ : ∃ y : ResidueField O, Reduces O (x/s) y :=
    ⟨_,Reduces.self (⟨_,mk⟩ : O)⟩
  obtain ⟨y,e⟩ := t₀
  have ny : y ≠ 0 := by
    intro u
    rw [u] at e
    exact big e
  have nx := (div_ne_zero_iff.mp (e.nonzero ny)).1
  have eq := O.mul_mem _ _ (as_member (e.inv ny)) m
  rwa [inv_div,div_mul_div_cancel₀ nx] at eq

theorem transport141 (c : Base139 O σ) (lim : Limits140 O σ)
    (b : Bound139 O σ s)
    (live : ¬ Tiny134 O s (varX139.eval σ) ∨ ¬ Tiny134 O s (varV139.eval σ) ∨
      ¬ Tiny134 O s (varB139.eval σ) ∨ ¬ Tiny134 O s (varA139.eval σ)) :
    s/(4*σ 13*σ 9) ∈ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have nz : (4:K)*σ 13 ≠ 0 := mul_ne_zero (by norm_num) c.nz
  rcases live with h|h|h|h
  · apply move141 b.bX h
    rw [scaleX140,mul_div_mul_left _ _ nz]
    exact lim.1
  · apply move141 b.bV h
    rw [scaleV140,mul_div_mul_left _ _ nz]
    exact lim.2.1
  · apply move141 b.bB h
    rw [scaleB140,mul_div_mul_left _ _ nz]
    exact lim.2.2.1
  · apply move141 b.bA h
    rw [scaleA140,mul_div_mul_left _ _ nz,div_self c.ng]
    exact O.one_mem

theorem shift141 (ns : s ≠ 0) (d : s/t ∈ O) (e : Tiny134 O s x) : Tiny134 O t x := by
  unfold Tiny134 at *
  have p := e.mul (Reduces.self (⟨_,d⟩ : O))
  rwa [div_mul_div_cancel₀ ns,zero_mul] at p

theorem correct141 (co : ConstantsIn O) (c : Base139 O σ) (lim : Limits140 O σ)
    (ed : Edges139 O σ) {aa : ResidueField O}
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :
    Corrected141 O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨s,ns,b,live,m,n,x,k⟩ := ed
  have q := transport141 c lim b live
  have go {x : K} (l : x/s ∈ O) : x/(4*σ 13*σ 9) ∈ O := by
    have z := O.mul_mem _ _ l q
    rwa [div_mul_div_cancel₀ ns] at z
  have pc := fitC139 co c b
  have ph := fitH139 co c b
  have pg := fitG139 co c b
  rw [zp,mul_zero,zero_sub] at pc
  rw [zh,mul_zero,zero_sub] at ph
  rw [zg,mul_zero,zero_sub] at pg
  have pos {x : K} (p : Tiny134 O s (-x)) : Tiny134 O s x := by
    unfold Tiny134 at *
    rw [neg_div] at p
    simpa only [neg_neg,neg_zero] using p.neg
  have C := pos pc
  have H := Tiny134.unit138 co 3 (by decide) (pos ph)
  have G := (pos pg).cancel ((coef136 co 12).mul ra) (mul_ne_zero (by norm_num) na)
  refine ⟨⟨go b.bU,go b.bF,go b.bL,go b.bM,go b.bN,go b.bX,go b.bV,go b.bB,go b.bA⟩,?_,?_,?_⟩
  · apply shift141 ns q
    convert C using 1
    simp only [linC139,Form65.eval]
    push_cast
    ring
  · apply shift141 ns q
    convert ((((((G.add H).sub C).add (m.num 3)).add (n.num 2)).sub (x.num 3)).add k) using 1
    simp only [linC139,linH139,linG139,Form65.eval]
    push_cast
    ring
  · apply shift141 ns q
    convert ((((G.sub (C.num 2)).add (m.num 3)).add (n.num 2)).sub x) using 1
    simp only [linC139,linG139,Form65.eval]
    push_cast
    ring

end QSR.Integration.Ord.AxisField.Lower
