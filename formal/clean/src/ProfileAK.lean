import MaximalAK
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


structure Drive (O : ValuationSubring K) (η r z a b : K) (n t w L J H : ResidueField O) : Prop where
  aa : Reduces O ((η*δ a-adot z r a b)/(η*r)) (da n t w L J)
  bb : Reduces O ((4*(η*δ b)-bdot z r a b)/(η*r)) (4*db n t w L J)
  cc : Reduces O ((η*δ (r^3)-cdot z r a)/(η*r)) 0
  oo : Reduces O (obs z r a b/(η*r)) (-ob n t w L J H)

theorem extract {d : K} {D : ResidueField O} (nr : r≠0)
    (se : Reduces O (N*r) R₀) (u : Reduces O (d/r) D) : Reduces O (N*d) (R₀*D) := by
  have q := se.mul u
  rwa [mul_assoc,mul_comm r,div_mul_cancel₀ _ nr] at q

theorem profile {T W L j : K} (co : ConstantsIn O) (g : Tangent69 h O η)
    (rz : Reduces O z n) (nn : n≠0) (dz : Pair74 h O η 1 n (n*(2-n)))
    (dt : Pair74 h O η 1 t (4*t))
    (dw : Pair74 h O η 1 w 0) (dl : Pair74 h O η 1 L₀ (-8*L₀))
    (dj : Pair74 h O η 1 J 0) (dh : Pair74 h O η 1 H 0)
    (rr : Reduces O r 0) (nr : r≠0)
    (ma : a∈intrinsic h) (mb : b∈intrinsic h) (mr : r∈intrinsic h)
    (ra : Reduces O a 0) (rb : Reduces O b 0)
    (ea : a=x-px z r-η*ax z T W L j) (eb : b=y-py z r-η*ay z T W L j)
    (de : Reduces O (δ η) 2) (dr : Reduces O ((η*δ r)/r) n)
    (motion : Drive O η r z a b n t w L₀ J H) :
    Profile O η r z x y T W L j n t w L₀ J H := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ne := mul_ne_zero g.ne nr
  have rc : Reduces O (r^3) 0 := by simpa using rr.pow 3
  have re : Reduces O (η*r) 0 := by simpa using g.tiny.mul rr
  obtain ⟨ρ,A,U,C,E,nρ,_,sa,sb,sc,se,neq⟩ := maximal ne re ra rb rc
  have qa := (extract ne se motion.aa).add (adot_read rz rr ra rb sa sb sc)
  have qb := (extract ne se motion.bb).add (bdot_read rz rr ra rb sa sb sc)
  have qc := (extract ne se motion.cc).add (cdot_read rz rr ra rb sa sb sc)
  rw [mul_sub,sub_add_cancel] at qa qb qc
  rw [mul_zero,zero_add] at qc
  have eq := (obs_read rz rr ra rb sa sb sc).unique (extract ne se motion.oo)
  have pe : Pair74 h O η ρ⁻¹ E ((n+2)*E) := by
    refine ⟨η*r,mul_mem g.inside mr,se,?_⟩
    have tmp := se.mul (dr.add de)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert tmp using 1
    · rw [mul_assoc ρ⁻¹ (η*r),mul_assoc η r,mul_add r,mul_comm r (η*δ r/r),div_mul_cancel₀ _ nr]
      ring
    · ring
  have four : Reduces O 4 4 := by simpa using num O 4
  have q := qb.div four (by norm_num)
  rw [mul_left_comm ρ⁻¹ (4:K),mul_div_cancel_left₀ _ (show (4:K)≠0 by norm_num)] at q
  obtain ⟨aa,bb,cc⟩ := projection (A:=A) (U:=U) (C:=C) co g nn dz dt dw dl dj dh pe
    ⟨a,ma,sa,by rw [mul_assoc];convert qa using 1;ring⟩
    ⟨b,mb,sb,by rw [mul_assoc];convert q using 1;ring⟩
    ⟨r^3,pow_mem mr _,sc,by rw [mul_assoc];exact qc⟩ (by linear_combination eq)
  have ok : E≠0 := by
    intro h0
    rw [h0,mul_zero] at aa bb cc
    exact neq ⟨aa,bb,cc,h0⟩
  refine ⟨ρ⁻¹,E,ok,se,?_,?_,?_⟩
  · rwa [←ea,←aa]
  · rwa [←eb,←bb]
  · rwa [←cc]

end QSR.Integration.Ord.AxisField.Lower.MixedAK
