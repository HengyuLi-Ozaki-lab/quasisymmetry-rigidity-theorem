import RegularAE
import SingularAE
import ExtractAE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace ConstAE
open FaceZ





open SmallAB EqualAD
variable {w x d t : ResidueField O} {Z : ℂ} {co : ConstantsIn O} {r : Remaining}

structure Outcome (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x d : ResidueField O) (Z α : ℂ) : Prop where
  hx : x=putConstant co α*w
  hd : d= -putConstant co α*(putConstant co (cst m)+w^2)
  cases : Choices Z α
  hq : (r.p₂ 1:ℂ)=0
  hr : 2*(m.b:ℂ)*(r.p₂ 2:ℂ)=(m.a:ℂ)*((m.b:ℂ)*(m.lam:ℂ)-4)
  hp : 4*(r.p₂ 0:ℂ)=12*α-12+8/Z+2*(m.b:ℂ)*(m.lam:ℂ)-4

theorem restrict (g : TangentT1 h O) (h0 : ConstantEnd h r co w x d t Z) :
    ∃ α : ℂ, Outcome m r co w x d Z α := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have const (z : ℂ) : DiffPair68 (intrinsic h) δ O (algebraMap ℂ (ResidueField O) z) 0 :=
    ⟨_,(intrinsic h).algebraMap_mem z,co.specialize z,by rw [Derivation.map_algebraMap];exact Reduces.zero O⟩
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using g.2.2.1 z hz
  have hw : DiffPair68 (intrinsic h) δ O w (-algebraMap ℂ (ResidueField O) (cst m)-w^2) :=
    ⟨_,l (first_coords h).2.1,h0.rw,h0.dw⟩
  have hx : DiffPair68 (intrinsic h) δ O x d := ⟨_,l (first_coords h).2.2.2,h0.rx,h0.dx⟩
  have tr : Transcendental ℂ w := h0.tr
  have u := h0.eq
  unfold eqs at u
  obtain ⟨R,H⟩ := primary h0.nt h0.rel u
  have J : Hop (algebraMap ℂ (ResidueField O) ((m.a:ℂ)*(m.b:ℂ))) (algebraMap ℂ (ResidueField O) Z) w x d := by
    rw [map_mul]
    exact H
  have R0 : Rad (algebraMap ℂ (ResidueField O) (m.a:ℂ)) (algebraMap ℂ (ResidueField O) (m.b:ℂ)) (algebraMap ℂ (ResidueField O) (m.lam:ℂ)) (algebraMap ℂ (ResidueField O) (r.p₂ 0:ℂ))
      (algebraMap ℂ (ResidueField O) (r.p₂ 1:ℂ)) (algebraMap ℂ (ResidueField O) (r.p₂ 2:ℂ)) (algebraMap ℂ (ResidueField O) Z) w x d := R
  have line : ∃ i α : ℂ, x=algebraMap ℂ (ResidueField O) i+algebraMap ℂ (ResidueField O) α*w := by
    by_cases ez : Z+4=0
    · have eq : Z= -4 := by linear_combination ez
      have rel : algebraMap ℂ (ResidueField O) Z*t^2=1 := h0.rel
      rw [eq,map_neg,map_ofNat] at J R0 rel
      have e := singularLine (A:=co3 m r) (B:=co4 m r) (C:=co5 m r) (E:=co6 m r)
        const reg na nb tr hw hx R0 J rel u
      exact ⟨0,1,by rwa [map_zero,map_one,zero_add,one_mul]⟩
    exact regularLine co const reg na h0.nZ ez tr hw hx R0 J
  obtain ⟨i,α,p⟩ := line
  have q := (hx.sub ((const i).add ((const α).mul hw))).vanish reg (sub_eq_zero.mpr p)
  have gd : d=algebraMap ℂ (ResidueField O) α*(-algebraMap ℂ (ResidueField O) ((m.a:ℂ)*(m.b:ℂ))-w^2) := by
    change d-(0+(algebraMap ℂ (ResidueField O) α*(-algebraMap ℂ (ResidueField O) ((m.a:ℂ)*(m.b:ℂ))-w^2)+w*0))=0 at q
    rw [mul_zero,add_zero,zero_add] at q
    exact sub_eq_zero.mp q
  obtain ⟨ei,ts,hq,hr,hp⟩ := classify m.laws.elliptic h0.nZ tr R0 J p gd
  rw [ei,map_zero,zero_add] at p
  refine ⟨α,p,?_,ts,hq,hr,hp⟩
  change d= -algebraMap ℂ (ResidueField O) α*(algebraMap ℂ (ResidueField O) ((m.a:ℂ)*(m.b:ℂ))+w^2)
  linear_combination gd

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
