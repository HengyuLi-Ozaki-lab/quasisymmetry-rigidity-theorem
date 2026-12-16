import TipsGk
import InitialGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe
open FastGg.Taylor (Params Curve Frame Near Tilt Drift Small View point)
open FastGj (phase0 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 guide force fault2 fault3 fault4 fault5)
open FastGi (Run)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 155000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d w U V J N A1 A2 A3 A4 A5 : ℂ}

structure Weight (p : Probe h O) (s : K) (w d : ℂ) : Prop where
  M5 : s^5*p.M∈O
  slope : p.ν=d*w
  good : d≠0

noncomputable def mon (s : K) (i : ℕ) (a : ℂ) := s^i*c a
noncomputable def error1 (q : Params) (N : ℂ) := N-phase3.start q
structure Position (p : Probe h O) (s : K) (q : Params) (N : ℂ) (Z : K)
    (Xv Tv : ℕ → K) (U V J A1 A2 A3 A4 A5 : ℂ) : Prop where
  du : Drift p s (Xv 0-phase5.atK q s) U
  dv : Drift p s (Tv 0-phase10.atK q s) V
  dz : Drift p s (Z-phase4.atK q s) J
  e1 : Drift p s (mon s 1 (error1 q N)) A1
  e2 : Drift p s (mon s 2 (fault2.start q)) A2
  e3 : Drift p s (mon s 3 (fault3.start q)) A3
  e4 : Drift p s (mon s 4 (fault4.start q)) A4
  e5 : Drift p s (mon s 5 (fault5.start q)) A5
  major : U=0 → V=0 → J=0 → A1=0 → A2=0 → A3=0 → A4=0 → A5=0 → p.M=(s^5)⁻¹

theorem derivative {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (D : Drift p s u J) (m : u∈intrinsic h) :
    Drift p s (δ u/c w) (-d*J) := by
  have v := (D.derive m).factor (as_member f.sm) (Near.fixed O s w⁻¹)
  rw [a.slope,show -(d*w)*J*w⁻¹= -d*J by have := f.nw;field_simp;ring,
    show c w⁻¹=(c w)⁻¹ from map_inv₀ _ _,←div_eq_mul_inv] at v
  exact v

theorem ident {x : K} (v : Drift p s x U) (r : Drift p s x V) : U=V :=
  v.value.symm.trans r.value

theorem level {n : ℕ} {b : ℂ} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (D : Drift p s (mon s n b) J) : (d-n)*J=0 := by
  have ms := as_member f.sm
  have de := derivative f a D (mul_mem (pow_mem f.ms _) ((intrinsic h).algebraMap_mem b))
  have mh := phase5.near q f.co ms
  rw [start5] at mh
  have r : Drift p s (mon s n b*Xv 0) (J*(1/2)) := by
    convert (D.factor ms mh).add (D.product M) using 1 <;> ring
  have y := r.factor ms (Near.fixed O s (-2*n))
  have eq : δ (mon s n b)/c w=mon s n b*Xv 0*c (-2*n) := by
    have cn : c (-2*n)= -2*n := by unfold c;rw [map_mul,map_neg,map_ofNat,map_natCast]
    have cb : δ (c b)=0 := Derivation.map_algebraMap δ b
    have nw : c w≠0 := (map_ne_zero _).mpr f.nw
    cases n with
    | zero =>
      unfold mon;rw [pow_zero,one_mul,cb,zero_div,cn,Nat.cast_zero,mul_zero,mul_zero]
    | succ n =>
      unfold mon
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,cb,mul_zero,zero_add,
        Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,f.ds,cn,Nat.succ_sub_one,pow_succ]
      field_simp
      ring
  rw [eq] at de
  linear_combination -(ident de y)

theorem vanish {n : ℕ} {b : ℂ} (sn : s≠0) (sm : s∈O)
    (pm : p.M=(s^5)⁻¹) (D : Drift p s (mon s n b) 0) (h5 : n≤5) : b=0 := by
  have sc := (Near.same O s).power p.co sm (5-n)
  have y := (D.factor sm sc).value
  have eq : p.M*(mon s n b*s^(5-n))=c b := by
    rw [pm,mon,mul_right_comm _ (c b),←pow_add,Nat.add_sub_of_le h5,
      ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 5 sn),one_mul]
  rw [eq,zero_mul,←mul_one (c b),p.Λ.scale,p.Λ.norm,mul_one] at y
  exact y

theorem shift {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (q' : Curve) (m : u∈intrinsic h)
    (D : Drift p s (u-q'.atK q s) J) (M : Drift p s (Xv 0-phase5.atK q s) U) :
    Drift p s (δ u/c w+2*phase5.atK q s*q'.rate.atK q s) (-d*J) := by
  have z := derivative f a D (sub_mem m (f.mem q'))
  have rm := q'.rate.near q f.co (as_member f.sm)
  rw [q'.flat] at rm
  have t := M.factor (as_member f.sm) rm
  have b := (z.sub t).sub t
  rw [mul_zero,sub_zero,sub_zero,map_sub,q'.derivative q f.ds] at b
  have nw : c w≠0 := (map_ne_zero _).mpr f.nw
  convert b using 1
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.FastGk
