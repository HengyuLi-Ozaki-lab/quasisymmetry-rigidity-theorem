import Assembly118
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


private theorem prod121 {O : ValuationSubring K} {σ E X Y : K}
    {x y μ : ResidueField O} (ns : σ ≠ 0)
    (tiny : Reduces O (σ^2/E) μ) (rx : Reduces O (X/σ) x) (ry : Reduces O (Y/σ) y) :
    Reduces O (X*Y/E) (x*y*μ) := by
  convert (rx.mul ry).mul tiny using 1
  rw [div_mul_div_comm,← pow_two,div_mul_div_cancel₀ (pow_ne_zero 2 ns)]

/-- Expansion of the first two combinations of the three observed rows.
The terms G(N−1), T(N−1) and G(C−1) are retained along with the quadratic products at scale G²/E. -/
theorem coeffs121 {O : ValuationSubring K} {ρ E T V G N C p₀ p₁ h₀ p w f x y m : K}
    {t μ : ResidueField O}
    (co : ConstantsIn O) (ne : E ≠ 0) (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ)
    (rv : Reduces O V 0)
    (st : Reduces O (T/G) t) (sg : Reduces O (G/G) 1) (se : Reduces O (E/G) 0)
    (rn : Reduces O N 1) (rc : Reduces O C 1)
    (sp₀ : Reduces O (p₀/G) 0) (sp₁ : Reduces O (p₁/G) 0) (sh₀ : Reduces O (h₀/G) 0)
    (sv : Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2))
    (dp : Reduces O ((ρ*δ p-(1-N+T-p₁))/E) ((1+μ*t*(3+4*t))/2))
    (ep : Reduces O ((p-(N+T+p₀+p₁))/E) 0)
    (ew : Reduces O ((w-(-1+3*T+4*G+h₀))/E) (μ*t*(1+2*t)))
    (ef : Reduces O ((f-(-8*T-4*G+3*E))/E) (-5*μ*t*(1+2*t)))
    (rp : Reduces O p 1)
    (hx : x=ρ*δ p+(2-V)*p-C*G)
    (hy : 2*y=x+w+(T+2*V-1)*p+2*C*G)
    (hm : 2*((V-1)*m)=(1+T)*x+(T-1)*w+(T^2+2*T*V-2*T+6*V-5)*p-2*f) :
    let Y := E+G*C-G*N+4*G-T*N+5*T+h₀+p₀
    let M := 4*E+G*C+G*N-2*G+3*T*N-7*T+4*N-2+h₀+3*p₀+4*p₁
    Reduces O (V/G) (-2*t-1) ∧ Reduces O ((p-N)/G) t ∧
      Reduces O ((2*y-Y)/E) (μ*t*(1+2*t)) ∧ Reduces O ((2*m-M)/E) (-(2*μ*t*(1+t))) ∧
      Reduces O ((2*m-(4*N-2))/G) (-4*t) := by
  intro Y M
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let X := -G*C+G*N+2*T*N+3*T+N+1+2*p₀+p₁
  have one := Reduces.one O
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have seven : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have unit : Reduces O (E/E) 1 := by rw [div_self ne]; exact one
  have relax {A : K} {a : ResidueField O} (p : Reduces O (A/E) a) :
      Reduces O (A/G) 0 := by
    have q := p.mul se
    rwa [div_mul_div_cancel₀ ne,mul_zero] at q
  have vg : Reduces O (V/G) (-2*t-1) := by
    convert ((relax sv).sub (two.mul st)).sub sg using 1 <;> ring
  have pg : Reduces O ((p-N)/G) t := by
    convert (((relax ep).add st).add sp₀).add sp₁ using 1 <;> ring
  have wg : Reduces O ((w+1)/G) (3*t+4) := by
    convert (((relax ew).add (three.mul st)).add (four.mul sg)).add sh₀ using 1 <;> ring
  have vp := prod121 ng tiny vg pg
  have tp := prod121 ng tiny st pg
  have ex : Reduces O ((x-X)/E) (μ*t*(3+5*t)) := by
    rw [hx]
    unfold X
    convert ((dp.add (two.mul ep)).sub vp).sub (sv.mul rn) using 1 <;> ring
  have xg : Reduces O ((x-(N+1))/G) (5*t) := by
    have a := ((((relax ex).sub (sg.mul rc)).add (sg.mul rn)).add
      ((two.mul st).mul rn)).add (three.mul st)
    unfold X at a
    convert (a.add (two.mul sp₀)).add sp₁ using 1 <;> ring
  have ey : Reduces O ((2*y-Y)/E) (μ*t*(1+2*t)) := by
    have a := ((((ex.add ew).sub ep).add tp).add (two.mul vp)).add
      ((two.mul sv).mul rn)
    rw [hy]
    unfold X at a
    unfold Y
    convert a.sub unit using 1 <;> ring
  have em : Reduces O ((2*m-M)/E) (-(2*μ*t*(1+t))) := by
    have tx := prod121 ng tiny st xg
    have tw := prod121 ng tiny st wg
    have tt := prod121 ng tiny st st
    have tv := prod121 ng tiny st vg
    have sx := ex.add tx
    have sw := ew.neg.add tw
    have sp := ((((tt.add (two.mul tv)).mul rp).sub (two.mul tp)).add (six.mul vp)).add
          (five.neg.mul ep)
    have mg : Reduces O ((M-(4*N-2))/G) (-4*t) := by
      have a := (((four.mul se).add (sg.mul rc)).add (sg.mul rn)).sub (two.mul sg)
      have b := (((a.add ((three.mul st).mul rn)).sub (seven.mul st)).add sh₀).add (three.mul sp₀)
      unfold M
      convert b.add (four.mul sp₁) using 1 <;> ring
    have vm := prod121 ng tiny vg mg
    have low := ((two.mul sv).mul (rn.add one)).sub (two.mul unit)
    have all := (((((sx.add sw).add sp).sub (two.mul ef)).sub vm).add low)
    have num : Reduces O ((V-1)*(2*m-M)/E) (2*μ*t*(1+t)) := by
      unfold X at all
      unfold M at all ⊢
      convert all using 1
      · linear_combination hm / E
      · ring
    have np : (0:ResidueField O)-1 ≠ 0 := by norm_num
    have q := num.div (rv.sub one) np
    rwa [mul_div_assoc (V-1),mul_div_cancel_left₀ _ ((rv.sub one).nonzero np),zero_sub,div_neg,div_one] at q
  have a := (((four.mul se).add (sg.mul rc)).add (sg.mul rn)).sub (two.mul sg)
  have b := (((a.add ((three.mul st).mul rn)).sub (seven.mul st)).add sh₀).add (three.mul sp₀)
  refine ⟨vg,pg,ey,em,?_⟩
  have q := relax em
  unfold M at q
  convert q.add (b.add (four.mul sp₁)) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower


