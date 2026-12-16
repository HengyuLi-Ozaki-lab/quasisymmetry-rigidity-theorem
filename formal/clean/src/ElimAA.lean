import CoreAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



noncomputable def P (w c : K) := 52*w*(7*w^2+4*c)
noncomputable def N (w c : K) := 2*(252*w^4+171*c*w^2+60*c^2)
noncomputable def S (w c : K) := 2*(7*w^2+4*c)*(10*w^2+2*c)

theorem down {z : K} (p : Tiny h z) : Small h z := by
  obtain ⟨l,ml,r,mr,rfl⟩ := p
  exact ⟨_,mul_mem (memU h) ml,_,mr,by ring⟩

theorem unfoldJ {w c x d y f a : K}
    (mw : w∈ringA h) (mc : c∈ringA h) (mx : x∈ringA h)
    (my : y∈ringA h) (ma : a∈ringA h)
    (p : Tiny h (LeadA w c y (a*uA h)))
    (q : Tiny h (LeadB w c x y f (a*uA h)))
    (z : Tiny h (LeadC w c x y f (a*uA h)))
    (j : Tiny h (J w c x d y (a*uA h))) :
    Small h (P w c*x-N w c) ∧ Small h (P w c*y-S w c) ∧ Tiny h (uA h*(a*G w c x d y)) := by
  have elim := (j.add (q.smul (show 39*w^2∈ringA h from (mul_mem (ofNat_mem _ 39) (pow_mem mw 2))))).sub
    (z.smul (show 12*w∈ringA h from (mul_mem (ofNat_mem _ 12) mw)))
  have force := elim.sub (p.smul (show -12*c+24*w^2-24*w*x+36*w*y∈ringA h from (add_mem
    (sub_mem (add_mem (mul_mem (neg_mem (ofNat_mem _ 12)) mc)
       (mul_mem (ofNat_mem _ 24) (pow_mem mw 2))) (mul_mem (mul_mem (ofNat_mem _ 24) mw) mx))
    (mul_mem (mul_mem (ofNat_mem _ 36) mw) my))))
  have sw : Small h (a*uA h) := (Divides.left _ _ _).smul ma
  have p0 : Small h (LeadA w c y 0) := by
    convert (down p).add (sw.smul (show (20:K)∈ringA h from (ofNat_mem _ 20))) using 1
    unfold LeadA
    ring
  have q0 : Small h (LeadB w c x y f 0) := by
    convert (down q).add (sw.smul (show (12:K)∈ringA h from (ofNat_mem _ 12))) using 1
    unfold LeadB
    ring
  have z0 : Small h (LeadC w c x y f 0) := by
    convert (down z).add (sw.smul (show 72*y-40*w-40*x ∈ ringA h from (sub_mem
        (sub_mem (mul_mem (ofNat_mem _ 72) my) (mul_mem (ofNat_mem _ 40) mw))
        (mul_mem (ofNat_mem _ 40) mx)))) using 1
    unfold LeadC
    ring
  refine ⟨?_,?_,?_⟩
  · convert ((q0.smul (show -169*w^2 ∈ ringA h from (mul_mem (neg_mem (ofNat_mem _ 169)) (pow_mem mw 2)))).add
      (z0.smul (show 52*w ∈ ringA h from (mul_mem (ofNat_mem _ 52) mw)))).add
      (p0.smul (show 60*c+222*w^2-104*w*x+104*w*y∈ringA h from (add_mem
        (sub_mem (add_mem (mul_mem (ofNat_mem _ 60) mc)
          (mul_mem (ofNat_mem _ 222) (pow_mem mw 2))) (mul_mem (mul_mem (ofNat_mem _ 104) mw) mx))
        (mul_mem (mul_mem (ofNat_mem _ 104) mw) my)))) using 1
    unfold P N LeadA LeadB LeadC
    ring
  · convert p0.smul (show 2*(7*w^2+4*c)∈ringA h from (mul_mem (ofNat_mem _ 2)
      (add_mem (mul_mem (ofNat_mem _ 7) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))) using 1
    unfold P S LeadA
    ring
  · convert force using 1
    unfold LeadA LeadB LeadC J G
    ring

theorem mxpoly (r : Remaining) (rows : FieldRows h r) (nt : torque h≠0) :
    Small h (P (W h) (q68 h)*X h-N (W h) (q68 h)) ∧
    Small h (P (W h) (q68 h)*speed h-S (W h) (q68 h)) ∧
    Tiny h (uA h*(realInclusion m.a*G (W h) (q68 h) (X h) (δ (X h)) (speed h))) := by
  obtain ⟨p,q,z⟩ := abc r rows nt
  exact unfoldJ (lo h _ (memW h)) (lo h _ (memQ h)) (memX h) (memY h)
    (memC h _) p q z (core r rows nt)

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
