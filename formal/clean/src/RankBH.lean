import TransferBH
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


variable {P Z Y A T I W S x : K} {w t : ResidueField O}
noncomputable def funG (P Z Y A I T W : K) :=
  576*P+1728*Z+288*Y+(1152*I+2736*T+64512*W)*A
noncomputable def funB (P Z Y A I T W : K) :=
  544*P+2304*Z+272*Y+(1088*I+568*T+90592*W)*A
noncomputable def funC (P Z Y A I T W : K) :=
  7568*P+19920*Z+5224*Y+(15136*I+87500*T+713696*W)*A
noncomputable def funF (P Z Y A I T W : K) :=
  -70240*P-157696*Z-48848*Y+(-140480*I-904552*T-5421280*W)*A

theorem unscale (co : ConstantsIn O) (n : ℕ) (hn : n≠0)
    (h : Tiny134 O S ((n:K)*x)) : Tiny134 O S x := by
  letI : CharZero (ResidueField O) := co.characteristic
  exact h.cancel (CubicI.num O n) (Nat.cast_ne_zero.mpr hn)

theorem rank3 (co : ConstantsIn O) (i : I∈O) (t0 : T∈O) (w0 : W∈O)
    (j : Tiny134 O S (funG P Z Y A I T W))
    (b : Tiny134 O S (funB P Z Y A I T W))
    (c : Tiny134 O S (funC P Z Y A I T W))
    (a : Tiny134 O S A) : Tiny134 O S P ∧ Tiny134 O S Z ∧ Tiny134 O S Y := by
  have lin (n m k : ℤ) : Tiny134 O S (((n:K)*I+m*T+k*W)*A) :=
    a.mul (O.toSubring.add_mem (O.toSubring.add_mem
      (O.toSubring.mul_mem (intCast_mem _ n) i) (O.toSubring.mul_mem (intCast_mem _ m) t0))
        (O.toSubring.mul_mem (intCast_mem _ k) w0))
  have j' := j.sub (lin 1152 2736 64512)
  have b' := b.sub (lin 1088 568 90592)
  have c' := c.sub (lin 15136 87500 713696)
  norm_num only [funG,funB,funC,Int.cast_ofNat,add_sub_cancel_right] at j' b' c'
  refine ⟨?_,?_,?_⟩
  · apply unscale co 103680 (by decide)
    convert ((j'.num 1231).sub (b'.num 612)).sub (c'.num 36) using 1
    norm_num; ring
  · apply unscale co 12096 (by decide)
    convert (b'.num 18).sub (j'.num 17) using 1
    norm_num; ring
  · apply unscale co 362880 (by decide)
    convert ((b'.num 1044).add (c'.num 252)).sub (j'.num 4297) using 1
    norm_num; ring

theorem rank4 (co : ConstantsIn O) (i : I∈O) (t0 : T∈O)
    (w0 : Reduces O W w) (nw : w≠0)
    (j : Tiny134 O S (funG P Z Y A I T W))
    (b : Tiny134 O S (funB P Z Y A I T W))
    (c : Tiny134 O S (funC P Z Y A I T W))
    (f : Tiny134 O S (funF P Z Y A I T W)) :
    Tiny134 O S P ∧ Tiny134 O S Z ∧ Tiny134 O S Y ∧ Tiny134 O S A := by
  have a : Tiny134 O S A := by
    refine Tiny134.cancel (y:=W) ?_ w0 nw
    apply unscale co 62208 (by decide)
    convert (((b.num 16552).sub (j.num 14241)).sub (c.num 4004)).sub (f.num 420) using 1
    norm_num [funG,funB,funC,funF]
    ring
  obtain ⟨p,z,y⟩ := rank3 co i t0 (as_member w0) j b c a
  exact ⟨p,z,y,a⟩

theorem Lens.readRef {v u : ℕ → K} {e : Split}
    (a : Lens O ρ θ σ τ v u)
    (r : Matched O θ 1 (e.product.eval v) (e.product.eval u))
    (i : Common O θ (e.M.eval v) (e.M.eval u)) :
    Tiny134 O 1 (e.N.eval u) := by
  let k := Form65.add (.mul vd e.A)
      (.add (.mul pd e.P) (.add (.mul zd e.Z) (.mul yd e.Y)))
  have p := r.ref
  change Tiny134 _ _ (e.M.eval u*e.N.eval u+vd.eval u*k.eval u) at p
  have q : Tiny134 O 1 (vd.eval u) := by rw [Tiny134,div_one];exact a.rightV
  have x := q.mul (a.bound k).right
  rw [mul_comm] at x
  have h := p.sub x
  rw [add_sub_cancel_right] at h
  obtain ⟨_,_,a,n⟩ := i.unit
  exact h.cancel a n

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
