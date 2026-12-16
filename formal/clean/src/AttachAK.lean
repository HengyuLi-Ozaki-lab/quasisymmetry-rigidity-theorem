import DataAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

variable {T W L j : K} {l j₀ i : ResidueField O}

noncomputable section


theorem attach (co : ConstantsIn O) (g : Tangent69 h O η) (nr : r≠0) (nn : n≠0)
    (d : Data h O η r z x y T W L j n t w l j₀ i)
    (motion : Drive O η r z (x-px z r-η*ax z T W L j) (y-py z r-η*ay z T W L j)
      n t w l j₀ i) :
    Profile O η r z x y T W L j n t w l j₀ i := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c := num O
  have two : Reduces O 2 2 := by simpa using c 2
  have main := (((c 4).neg.mul d.rj).sub ((c 48).mul d.rl))
  have last := ((c 4).mul d.rt).div (d.rz.pow 2) (pow_ne_zero 2 nn)
  have tail := (c 30).mul d.rw
  have hX' : Reduces O (ax z T W L j) (ax n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      (((((main.sub d.rt).add ((c 13).mul d.rw)).add
        ((((c 3).mul d.rt).sub tail).div d.rz nn)).add last).div two (by norm_num))
  have hY' : Reduces O (ay z T W L j) (ay n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      ((((main.sub ((c 3).mul d.rt)).add ((c 13).mul d.rw)).add ((d.rt.sub tail).div d.rz nn)).add last)
  have ra := d.ra.sub hX'
  have rb := d.rb.sub hY'
  rw [sub_self] at ra rb
  have pass {u v : K} (s : Reduces O (u/η-v) 0) : Reduces O (u-η*v) 0 := by
    have a := g.tiny.mul s
    rwa [mul_sub,mul_div_cancel₀ _ g.ne,mul_zero] at a
  have ma : px z r∈intrinsic h :=
    add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 6)) d.mz) d.mr)
      (mul_mem (mul_mem (ofNat_mem _ 24) d.mz) (pow_mem d.mr 2))
  have mb : py z r∈intrinsic h :=
    sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) d.mz) d.mr)
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 24) d.mz)
        (sub_mem d.mz (ofNat_mem _ 2))) (pow_mem d.mr 2))
  have mt := d.mt
  have ml := d.ml
  have mw := d.mw
  have mj := d.mj
  have mz := d.mz
  have mX : ax z T W L j ∈ intrinsic h := by
    unfold ax
    repeat' first | assumption | exact ofNat_mem _ _ | apply mul_mem | apply add_mem |
      apply inv_mem | apply div_mem | apply neg_mem | apply sub_mem | apply pow_mem
  have mY : ay z T W L j ∈ intrinsic h := by
    unfold ay
    repeat' first | assumption | exact ofNat_mem _ _ | apply mul_mem | apply add_mem |
      apply inv_mem | apply div_mem | apply neg_mem | apply sub_mem | apply pow_mem
  exact profile co g d.rz nn d.dn d.tdot d.wdot d.ldot d.jdot d.idot d.rr nr
    (sub_mem (sub_mem d.mx ma) (mul_mem g.inside mX))
    (sub_mem (sub_mem d.my mb) (mul_mem g.inside mY)) d.mr
    (pass ra) (pass rb) rfl rfl (by rw [d.de];simpa using d.hx.term.neg) d.sr motion
end
end QSR.Integration.Ord.AxisField.Lower.MixedAK
