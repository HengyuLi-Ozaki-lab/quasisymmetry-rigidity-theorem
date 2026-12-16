import SolveAR
import PhysicalAR
import RateSlopeAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


variable {z T W L J ξ x y p₀ E ζ u₁ v₁ : K}
variable {l j i a c₀ d ρ : ResidueField O}

theorem forceK (co : ConstantsIn O) (g : Tangent69 h O η)
    (hn : n≠0) (nt : t≠0) (nw : w≠0)
    (mz : z∈intrinsic h) (mt : T∈intrinsic h) (mw : W∈intrinsic h) (ml : L∈intrinsic h)
    (mj : J∈intrinsic h) (mr : ζ∈intrinsic h) (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (rz : Reduces O z n) (rt : Reduces O T t)
    (rw : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j)
    (rr : Reduces O ξ ρ) (rs : Reduces O ζ (4*n^2*ρ))
    (rx : Reduces O x (leadX n t w ρ l j)) (ry : Reduces O y (leadY n t w ρ l j))
    (rd : Reduces O (δ W) (corrW t w l a))
    (de : δ η= -p₀) (dt : η*δ T=(2-p₀)*T) (dl : η*δ L=2*(p₀-2)*L)
    (dj : δ J=0)
    (dE : η*δ E=(2-z)*E) (he : E=4*z+4*z^2*(η*ξ))
    (hζ : ζ=(E-4*z)/η) (eζ : ζ=4*z^2*ξ)
    (ex : p₀= -2+η*x) (ey : η*δ p₀=η*y)
    (a₁ : x=leadX z T W ξ L J+η*u₁) (a₂ : y=leadY z T W ξ L J+η*v₁)
    (pr : Pair74 h O η 1 (beta n t w ρ l j i a c₀ d) (dotBeta n t w ρ l j i a c₀ d))
    (rm : Reduces O ((eqM2g p₀ z E (η*δ z)/η-mu z T W L)/η) (resP n t w ρ l j i a c₀ d))
    (ra : Reduces O ((η*δ z-z*(2-z))/η) (corrZ n t w ρ l))
    (ru : Reduces O u₁ (alpha n t w ρ l j i a c₀ d))
    (rv : Reduces O v₁ (beta n t w ρ l j i a c₀ d+4*alpha n t w ρ l j i a c₀ d))
    (rq : Reduces O ((eqQ2g p₀ z E (η*δ p₀) (η*δ (η*δ p₀))/η-qu z T)/η) (obsQ n t w ρ l j i a c₀ d)) :
    (41-16*n)*(19*SingleAN.invariant (4*n^2*ρ) n t w l-16)=9*(n+1) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let r := (eqM2g p₀ z E (η*δ z)/η-mu z T W L)/η
  let Z := (η*δ z-z*(2-z))/η
  have em : eqM2g p₀ z E (η*δ z)/η=mu z T W L+η*r := centered g.ne rfl
  have sz : η*δ z=z*(2-z)+η*Z := centered g.ne rfl
  have dz := dzeta g.ne de dE hζ em
  have nz := rz.nonzero hn
  have eq : gap z T W ζ L J=leadY z T W ξ L J-4*leadX z T W ξ L J := by
    rw [eζ,lead_gap _ _ _ _ _ _ nz]
  have es : y-4*x=gap z T W ζ L J+η*(v₁-4*u₁) := by rw [eq,a₁,a₂]; ring
  have mg : gap z T W ζ L J ∈ intrinsic h :=
    sub_mem (add_mem (sub_mem (sub_mem (add_mem (mul_mem (ofNat_mem _ 4) mj)
      (mul_mem (ofNat_mem _ 48) ml)) mt) (mul_mem (ofNat_mem _ 13) mw))
      (div_mem (add_mem (add_mem (mul_mem (neg_mem (ofNat_mem _ 5)) mt)
        (mul_mem (ofNat_mem _ 30) mw)) (mul_mem (ofNat_mem _ 3) mr)) mz))
      (div_mem (mul_mem (ofNat_mem _ 4) mt) (pow_mem mz 2))
  have mb : v₁-4*u₁∈intrinsic h := by
    have f := div_mem (sub_mem (sub_mem my (mul_mem (ofNat_mem _ 4) mx)) mg) g.inside
    rwa [es,add_sub_cancel_left,mul_div_cancel_left₀ _ g.ne] at f
  have four : Reduces O 4 4 := by simpa using num O 4
  have two : Reduces O 2 2 := by simpa using num O 2
  have b := rv.sub (four.mul ru)
  rw [add_sub_cancel_right] at b
  have db := rateApply g mb b pr
  have motion := moveGap g.ne de ex ey es (slopeGap g.ne nz sz dt dl ex dj dz)
  rw [eq] at motion
  conv_rhs at motion => rw [ex]
  -- Change p and y only in the two slots of eqQ, keeping its last entry intact.
  have hh : Reduces O ((eqQ2g (-2+η*x) z (4*z+4*z^2*(η*ξ)) (η*y)
        (η*δ (η*δ p₀))/η-qu z T)/η) (obsQ n t w ρ l j i a c₀ d) := by
    rw [←he,←ex,←ey]; exact rq
  rw [cutQ nz g.ne a₁ a₂ motion] at hh
  have dr := dGap_read co hn rz rt rw rs rl rx ra rd rm
  have d₁ := db.sub ((two.mul (two.neg.add (g.tiny.mul rx))).mul (rv.sub (four.mul ru)))
  have d₂ := (d₁.add dr).sub (rx.mul ((leadY_read co hn rz rt rw rr rl
    rj).sub (four.mul (leadX_read co hn rz rt rw rr rl
    rj))))
  have sb := ((((four.mul d₂).add ((num O 16).mul rv)).add ((Qx_read rz).mul ru)).add
     ((Qy_read rz).mul rv)).add (QR_read g.tiny rz rr rx ry)
  have key := sb.unique hh
  rw [zero_mul,add_zero,add_sub_cancel_right] at key
  apply conclude n t w ρ l j i a c₀ d hn nt nw
  convert key using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
