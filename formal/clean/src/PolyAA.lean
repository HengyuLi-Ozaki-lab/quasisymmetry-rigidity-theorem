import ElimAA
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



noncomputable def dp (w c : K) := 52*(21*w^2+4*c)
noncomputable def dn (w c : K) := 2016*w^3+684*c*w
noncomputable def DL (w c : K) := dp w c*(-w^2-c)
noncomputable def DF (w c : K) := dn w c*(-w^2-c)
noncomputable def Q (w c : K) :=
  384*(11584*c^4-32*c^3*w^2+94556*c^2*w^4+132398*c*w^6+56889*w^8)

theorem dotX (nt : torque h≠0) (p : Small h (P (W h) (q68 h)*X h - N (W h) (q68 h))) :
    Small h (P (W h) (q68 h)*δ (X h)+DL (W h) (q68 h)*X h-DF (W h) (q68 h)) := by
  have mw := lo h _ (memW h)
  have mc := lo h _ (memQ h)
  have ma : dp (W h) (q68 h)∈ringA h := by
    unfold dp;exact (mul_mem (ofNat_mem _ 52)
      (add_mem (mul_mem (ofNat_mem _ 21) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))
  have mb : dn (W h) (q68 h)∈ringA h := by
    unfold dn;exact (add_mem
      (mul_mem (ofNat_mem _ 2016) (pow_mem mw 3)) (mul_mem (mul_mem (ofNat_mem _ 684) mc) mw))
  have z : Small h (uA h) := Divides.left _ _ _
  have err := (z.mul (dWtail h)).mul (sub_mem (mul_mem ma (memX h)) mb)
  have r := smallD nt p
  have dnat (n : ℕ) : δ n = 0 := by simpa only [map_natCast] using δ.map_algebraMap (n:ℂ)
  have dc : δ (q68 h)=0 := by
    simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero]
  simp only [P,N,map_sub,map_add,pow_succ,pow_zero,mul_one,Derivation.leibniz,smul_eq_mul,
    dc,show δ (52:K)=0 from dnat 52,show δ (7:K)=0 from dnat 7,
    show δ (4:K)=0 from dnat 4,show δ (2:K)=0 from dnat 2,
    show δ (252:K)=0 from dnat 252,show δ (171:K)=0 from dnat 171,
    show δ (60:K)=0 from dnat 60, Derivation.map_one_eq_zero,dw nt] at r
  convert r.sub err using 1
  unfold P DL DF dp dn
  ring

theorem finalQ {w c x y d : K}
    (mw : w∈ringA h) (mc : c∈ringA h) (mx : x∈ringA h) (my : y∈ringA h)
    (p : Small h (P w c*x-N w c)) (q : Small h (P w c*y-S w c))
    (z : Small h (P w c*d+DL w c*x-DF w c)) :
    Small h (P w c^2 * G w c x d y-Q w c) := by
  have mp : P w c∈ringA h := by
    unfold P;exact (mul_mem (mul_mem (ofNat_mem _ 52) mw)
      (add_mem (mul_mem (ofNat_mem _ 7) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))
  have mn : N w c∈ringA h := by
    unfold N;exact (mul_mem (ofNat_mem _ 2)
      (add_mem (add_mem (mul_mem (ofNat_mem _ 252) (pow_mem mw 4))
      (mul_mem (mul_mem (ofNat_mem _ 171) mc) (pow_mem mw 2))) (mul_mem (ofNat_mem _ 60) (pow_mem mc 2))))
  have ms : S w c∈ringA h := by
    unfold S;exact (mul_mem (mul_mem (ofNat_mem _ 2)
      (add_mem (mul_mem (ofNat_mem _ 7) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))
      (add_mem (mul_mem (ofNat_mem _ 10) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 2) mc)))
  have ml : DL w c∈ringA h := by
    unfold DL dp;exact (mul_mem (mul_mem (ofNat_mem _ 52)
      (add_mem (mul_mem (ofNat_mem _ 21) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc))) (sub_mem (neg_mem (pow_mem mw 2)) mc))
  have g := z.smul (show -192 * P w c∈ringA h from (mul_mem (neg_mem (ofNat_mem _ 192)) mp))
  have a := p.smul (show 192*DL w c-1056*w*P w c+768*(P w c*x+N w c)-1152*P w c*y∈ringA h from (sub_mem
      (add_mem (sub_mem (mul_mem (ofNat_mem _ 192) ml) (mul_mem (mul_mem (ofNat_mem _ 1056) mw) mp))
      (mul_mem (ofNat_mem _ 768) (add_mem (mul_mem mp mx) mn)))
      (mul_mem (mul_mem (ofNat_mem _ 1152) mp) my)))
  have b := q.smul (show -720*w*P w c-1152*N w c+1536*(P w c*y+S w c)∈ringA h from (add_mem
    (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 720)) mw) mp) (mul_mem (ofNat_mem _ 1152) mn))
      (mul_mem (ofNat_mem _ 1536) (add_mem (mul_mem mp my) ms))))
  convert (g.add a).add b using 1
  unfold G P Q N S DL DF dp dn
  ring

theorem mulU {x : K} (p : Small h x) : Tiny h (uA h*x) := by
  obtain ⟨r,mr,s,ms,rfl⟩ := p
  exact ⟨r,mr,_,mul_mem (memU h) ms,by ring⟩

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
