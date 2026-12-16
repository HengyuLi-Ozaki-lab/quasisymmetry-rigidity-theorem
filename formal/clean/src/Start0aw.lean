import Final0av
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First0aw
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as Scale0at Taylor0av
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}
variable {w t : ResidueField O} {x : K} {a v b : ℕ→ResidueField O}

theorem clear (p : Scene h O s w t) (dv : Taylor0av.Jet O (deriv s) (δ s) v)
    (dt : Taylor0av.Jet O (deriv s) (torque h) b)
    (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O) (gn : GainsN1s h O) :
    v 1=0 ∧ b 1=0 := by
  have ne := p.rate0.nonzero one_ne_zero
  obtain ⟨d,hc,_⟩ := Strong0aa.leading g gn
  have ed : δ (δ s) = -(s*Strong0aa.corr h) := by
    rw [p.rate,map_neg,Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.rate]
    unfold Strong0aa.corr
    ring
  have sd : Reduces O (δ (δ s)) 0 := by
    rw [ed]
    simpa only [zero_mul,neg_zero] using (p.ts.mul hc).neg
  have st : Reduces O (δ (torque h)) 0 := by
    have hit := smulW1f g.te (Strong0aa.torque_fit g ok gn)
    rw [mul_div_cancel₀ _ g.ne] at hit
    exact hit
  have d (z : K) (c : ℕ→ResidueField O) (dz : Taylor0av.Jet O (deriv s) z c)
      (sz : Reduces O (δ z) 0) : c 1=0 := by
    have dr : Reduces O (deriv s z) (c 1) := by
      simpa only [Nat.factorial_one,Nat.cast_one,one_mul,Function.iterate_one] using dz 1
    have e : δ s * deriv s z=δ z := mul_inv_cancel_left₀ ne _
    have val := p.rate0.mul dr
    rw [e,one_mul] at val
    exact val.unique sz
  exact ⟨d _ _ dv sd,d _ _ dt st⟩

structure Initial {E : Type} [Field E] (l v a b : ℕ→E) (ξ : E) : Prop
    extends Taylor0av.Equations l v a b where
  v1 : v 1=0
  t1 : b 1=0
  na : l 2≠0
  nb : l 3≠0
  nw : a 0≠0
  q0 : l 7=0
  p0 : l 6=(5*ξ-22)/12+l 3*l 4/2
  r2 : l 3*l 8/l 2=(ξ-11)/3+l 3*l 4/2
  f1 : l 13-3*l 10-l 3/l 2*l 15=0

theorem start (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : Time0s.StrongEnd h O) :
    ∃ (v a b : ℕ→ResidueField O),
      Initial (labels m r co) v a b (putConstant co (Bound0y.tag m r:ℂ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨s,w,t,v,a,b,p,gn,dv,_,dt,eq⟩ := Taylor0av.extract r rows ends co strong
  obtain ⟨out,bad,mw⟩ := strong
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun v => bad v.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  have zr := (boundedN1p r rows mv ok).2.1
  subst R
  obtain ⟨v1,t1⟩ := clear p dv dt mv ok gn
  have pr := (Time0s.physical_end r rows ends co out bad mw).2.1.1
  have fs := (Strong0aa.strong rows ends co ⟨out,bad,mw⟩).1
  let φ := (putConstant co).comp Complex.ofRealHom
  have na : φ m.a≠0 := (map_ne_zero _).mpr m.a_ne
  have nb : φ m.b≠0 := (map_ne_zero _).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  refine ⟨v,a,b,eq,v1,t1,na,nb,?_,?_,?_,?_,?_⟩
  · intro h
    have z := eq.quad
    rw [h,zero_pow (by decide),mul_zero,zero_add] at z
    exact mul_ne_zero na nb z
  · change φ (r.p₂ 1)=0
    rw [pr.1,map_zero]
  · change φ (r.p₂ 0)=(5*φ (Bound0y.tag m r)-22)/12+φ m.b*φ m.lam/2
    have q := congrArg φ pr.2.1
    simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat] at q
    unfold Bound0y.tag
    simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat]
    convert q using 1
    ring
  · change φ m.b*φ (r.p₂ 2)/φ m.a = (φ (Bound0y.tag m r)-11)/3+φ m.b*φ m.lam/2
    have q := congrArg φ pr.2.2
    simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat] at q
    unfold Bound0y.tag
    simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat]
    convert q using 1
    ring
  · change φ (r.f₃ 1)-3*φ (r.m₂ 1)-φ m.b/φ m.a*φ (r.f₃ 3)=0
    have q := congrArg φ fs
    simpa only [Label0z.D,map_add,map_sub,map_mul,map_div₀,map_ofNat,map_zero] using q

end QSR.Integration.Ord.AxisField.Lower.First0aw
