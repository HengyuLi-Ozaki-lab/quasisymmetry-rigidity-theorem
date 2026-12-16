import Grid0av
import Final0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Taylor0av
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as Scale0at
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

noncomputable def ric {E : Type} [Field E] (l v a b : ℕ→E) : ℕ→E :=
  prod (sc 16) (prod v (diff a)) -
  ((-(prod (sc 16) (power a 2 + prod (sc (l 2)) (sc (l 3)))) -
    prod (prod (prod (sc 4) (sc (l 2))) (sc (l 4) - prod (sc 2) b)) (power Taylor0av.shift 2)) -
    prod (power (sc (l 2)) 2) (power (power Taylor0av.shift 2) 2))

structure Equations {E : Type} [Field E] (l v a b : ℕ→E) : Prop where
  start : v 0=1
  quad : 2*(a 0)^2+l 2*l 3=0
  dw : ric l v a b=0
  rr : series (assign l v a b) (assemble rowRParts)=0
  rh : series (assign l v a b) (assemble rowHParts)=0
  rj : series (assign l v a b) (assemble rowJParts)=0

noncomputable def labels (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O) : ℕ→ResidueField O :=
  fun j => putConstant co ((consts m r j):ℂ)

theorem scene_ric (r : Remaining) (c : Scene h O s w t)
    (g : Jet O (deriv s) (δ s) v) (rw : Jet O (deriv s) (W h) a)
    (rt : Jet O (deriv s) (torque h) b) :
    ric (labels m r c.co) v a b=0 := by
  have ar := constant (D:=deriv s) c.co (m.a:ℂ)
  have br := constant (D:=deriv s) c.co (m.b:ℂ)
  have lr := constant (D:=deriv s) c.co (m.lam:ℂ)
  have two := natural (D:=deriv s) c.co 2
  have four := natural (D:=deriv s) c.co 4
  have N := natural (D:=deriv s) c.co 16
  simp only [Nat.cast_ofNat] at two four N
  have ds := (time c.toClock).pow c.co 2
  have right := ((N.mul ((rw.pow c.co 2).add (ar.mul br))).neg.sub
    (((four.mul ar).mul (lr.sub (two.mul rt))).mul ds)).sub
    ((ar.pow c.co 2).mul (ds.pow c.co 2))
  have left := N.mul (g.mul rw.diff)
  have eq : δ s * deriv s (W h) = δ (W h) := mul_inv_cancel_left₀ (c.rate0.nonzero one_ne_zero) _
  rw [eq,c.shear] at left
  exact (left.sub right).null c.co (sub_self _)

theorem ringR : isRing (assemble rowRParts)=true := by decide +kernel
theorem ringH : isRing (assemble rowHParts)=true := by decide +kernel
theorem ringJ : isRing (assemble rowJParts)=true := by decide +kernel

theorem transfer (r : Remaining) (rows : FieldRows h r) (c : Scene h O s w t)
    (g : Jet O (deriv s) (δ s) v) (rw : Jet O (deriv s) (W h) a)
    (rt : Jet O (deriv s) (torque h) b)
    (hp : 2*w^2+putConstant c.co ((m.a:ℂ)*(m.b:ℂ))=0) :
    Equations (labels m r c.co) v a b := by
  have q := series_jet c.co (grid_jet r c g rw rt)
  refine ⟨g.head.unique c.rate0,?_,scene_ric r c g rw rt,
    (q _ ringR).null c.co (realR r rows c.eq),
    (q _ ringH).null c.co (realH r rows c.eq),
    (q _ ringJ).null c.co (realJ r rows c.eq)⟩
  rw [rw.head.unique c.rw]
  rw [map_mul] at hp
  exact hp

theorem extract (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : Time0s.StrongEnd h O) :
    ∃ (s : K) (w t : ResidueField O) (v a b : ℕ→ResidueField O),
      Scene h O s w t ∧ GainsN1s h O ∧ Jet O (deriv s) (δ s) v ∧
      Jet O (deriv s) (W h) a ∧ Jet O (deriv s) (torque h) b ∧
      Equations (labels m r co) v a b := by
  obtain ⟨s,w,t,c,hp,G,u,v0,x,_⟩ := Scale0at.start r rows ends co strong
  obtain ⟨v,g⟩ := Taylor0av.pick co u
  obtain ⟨a,rw⟩ := Taylor0av.pick co v0
  obtain ⟨b,rt⟩ := Taylor0av.pick co x
  exact ⟨s,w,t,v,a,b,c,G,g,rw,rt,transfer r rows c g rw rt hp⟩

end QSR.Integration.Ord.AxisField.Lower.Taylor0av
