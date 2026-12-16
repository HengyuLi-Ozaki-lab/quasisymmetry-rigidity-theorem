import ModelsW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s x y : K}

noncomputable def fillW4b (σ : ℕ → K) (x v : K) (a b c : Form65) : K :=
  4*σ 13*(a.eval σ*x + (b.eval σ*v+c.eval σ))

noncomputable def solveUW4b (σ : ℕ → K) (x v : K) (p : Form65) : K :=
  -fillW4b σ x v CxW4b CvW4b p

noncomputable def solveHW4b (σ : ℕ → K) (x v : K) (p h : Form65) : K :=
  HuW4b.eval σ*solveUW4b σ x v p + fillW4b σ x v HxW4b HvW4b h

noncomputable def solveDW4b (σ : ℕ → K) (x v : K) (p j : Form65) : K :=
  DuW4b.eval σ*solveUW4b σ x v p + fillW4b σ x v DxW4b DvW4b j

noncomputable def solveFW4b (σ : ℕ → K) (x v : K) (p h j : Form65) : K :=
  -(solveHW4b σ x v p h + 3*solveDW4b σ x v p j) / 6

noncomputable def solveLW4b (σ : ℕ → K) (x v : K) (p h j : Form65) : K :=
  (solveHW4b σ x v p h - 3*solveDW4b σ x v p j) / 6

theorem liftW4b (c : Base139 O σ) {t : K}
    (e : Tiny134 O (σ 9*σ 9) t) :
    Tiny134 O (monW4a.eval σ) (σ 13*t) := by
  unfold Tiny134
  rw [monW4a_eval,pow_two,mul_comm _ (σ 13),mul_div_mul_left _ _ c.nz]
  exact e

theorem solveHiddenW4b (co : ConstantsIn O) (c : Base139 O σ) {p h j : Form65}
    (ex : Tiny134 O (σ 9*σ 9) (coreX140.eval σ - x))
    (ev : Tiny134 O (σ 9*σ 9) (coreV140.eval σ - y))
    (ep : Tiny134 O (monW4a.eval σ)
      ((hiddenW4b CuW4b CfW4b ClW4b CxW4b CvW4b p).eval σ))
    (eh : Tiny134 O (monW4a.eval σ)
      ((hiddenW4b HuW4b HfW4b HlW4b HxW4b HvW4b h).eval σ))
    (ej : Tiny134 O (monW4a.eval σ)
      ((hiddenW4b DuW4b DfW4b DlW4b DxW4b DvW4b j).eval σ)) :
    Tiny134 O (monW4a.eval σ) (varU139.eval σ - solveUW4b σ x y p) ∧
    Tiny134 O (monW4a.eval σ) (varF139.eval σ - solveFW4b σ x y p h j) ∧
    Tiny134 O (monW4a.eval σ) (varL139.eval σ - solveLW4b σ x y p h j) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have move {a b d e f k : Form65}
      (w : Tiny134 O (monW4a.eval σ) ((hiddenW4b a b d e f k).eval σ)) :
      Tiny134 O (monW4a.eval σ)
        (a.eval σ*varU139.eval σ + (b.eval σ*varF139.eval σ + d.eval σ*varL139.eval σ)
          + fillW4b σ x y e f k) := by
    have r := (liftW4b c ((ex.mul (member131 c.mem e)).add (ev.mul (member131 c.mem f)))).num 4
    change Tiny134 O _ (a.eval σ*varU139.eval σ + (b.eval σ*varF139.eval σ +
      d.eval σ*varL139.eval σ) + ((4:ℤ):K)*σ 13*
        (e.eval σ*coreX140.eval σ+(f.eval σ*coreV140.eval σ+k.eval σ))) at w
    convert w.sub r using 1
    unfold fillW4b
    push_cast
    ring
  have pu := move ep
  have ph := move eh
  have pj := move ej
  change Tiny134 O _ (((1:ℤ):K)*varU139.eval σ + (((0:ℤ):K)*varF139.eval σ +
    ((0:ℤ):K)*varL139.eval σ) + _) at pu
  change Tiny134 O _ (HuW4b.eval σ*varU139.eval σ + (((3:ℤ):K)*varF139.eval σ +
    ((-3:ℤ):K)*varL139.eval σ) + _) at ph
  change Tiny134 O _ (DuW4b.eval σ*varU139.eval σ + (((1:ℤ):K)*varF139.eval σ +
    ((1:ℤ):K)*varL139.eval σ) + _) at pj
  have eu : Tiny134 O (monW4a.eval σ) (varU139.eval σ - solveUW4b σ x y p) := by
    convert pu using 1
    unfold solveUW4b
    push_cast
    ring
  have rh := ph.sub (eu.mul (member131 c.mem HuW4b))
  have rj := pj.sub (eu.mul (member131 c.mem DuW4b))
  refine ⟨eu,?_,?_⟩
  · apply Tiny134.unit138 co 6 (by decide)
    convert rh.add (rj.num 3) using 1
    unfold solveFW4b solveHW4b solveDW4b
    push_cast
    ring
  · apply Tiny134.unit138 co 6 (by decide)
    convert (rj.num 3).sub rh using 1
    unfold solveLW4b solveHW4b solveDW4b
    push_cast
    ring

end QSR.Integration.Ord.AxisField.Lower
