import NormTG
import DominantTF
import FlightTF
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
namespace CommonTG
open FaceZ





section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


structure Place (h : Ready u m) (O : ValuationSubring K) : Prop where
  co : ConstantsIn O
  memk : k h∈O
  ik : (k h)⁻¹∈O
  mw : W h∈O

noncomputable def offset (h : Ready u m) :=
    realInclusion m.lam/2 - (realInclusion m.a/2)*((k h)⁻¹)^2 -
      (k h^2/(2*realInclusion m.a))*(q68 h + W h^2)

theorem torsion (h : Ready u m) :
    torque h = offset h - k h^2/(2*realInclusion m.a) * δ (W h) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a≠0 :=
    (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have l : δ (W h)+q68 h+W h^2 =
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2) := shear_law h
  have c : k h^2/(2*realInclusion m.a)*(realInclusion m.a/k h^2) = 1/2 := by
    rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero na)
      (pow_ne_zero _ nk)) two_ne_zero]
    ring
  have r : δ (W h)+q68 h+W h^2 = (realInclusion m.a/k h^2) *
      (realInclusion m.lam-realInclusion m.a*(k h)⁻¹^2-2*torque h) := by
    simp only [div_eq_mul_inv,←inv_pow] at l ⊢
    linear_combination l
  unfold offset
  linear_combination (k h^2/(2*realInclusion m.a))*r+
    (realInclusion m.lam-realInclusion m.a*(k h)⁻¹^2-2*torque h)*c

theorem Place.integral (g : Place h O) :
    offset h∈O ∧ k h^2/(2*realInclusion m.a)∈O := by
  have c : k h^2/(2*realInclusion m.a)∈O := by
    rw [div_eq_mul_inv]
    apply O.toSubring.mul_mem (O.pow_mem g.memk 2)
    simpa only [realInclusion,map_inv₀,map_mul,map_ofNat] using g.co (2*(m.a:ℂ))⁻¹
  have r (x : ℝ) : realInclusion x/2∈O := by
    simpa only [realInclusion,map_div₀,map_ofNat] using g.co ((x:ℂ)/2)
  refine ⟨?_,c⟩
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (r _)
    (O.toSubring.mul_mem (r _) (O.pow_mem g.ik 2))) (O.toSubring.mul_mem c
    (O.toSubring.add_mem (Spectrum0x.c_mem h g.co) (O.pow_mem g.mw 2)))

theorem wMem (h : Ready u m) : W h∈intrinsic h := by
  have mL : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact mL (first_coords h).2.1

theorem Place.slow (g : Place h O) (p : Clock h O E) :
    Reduces O (E*X h) 0 ∧ Reduces O (E*torque h) 0 := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have sx := smulW1f (p.still _ mk g.memk) g.ik
  rw [←div_eq_mul_inv,mul_div_assoc] at sx
  have st := (smulW1f p.se g.integral.1).sub
    (smulW1f (p.still _ (wMem h) g.mw) g.integral.2)
  rw [sub_zero] at st
  refine ⟨sx,?_⟩
  convert st using 1
  rw [torsion]
  ring

theorem Place.pole_condition (g : Place h O) (o : ¬(X h∈O ∧ torque h∈O))
    (ns : s≠0) (all : Still75 h O s) : s⁻¹∉O := by
  intro is
  have reg (x : K) (mx : x∈intrinsic h) (ix : x∈O) : δ x∈O := by
    have z := O.toSubring.mul_mem is (as_member (all x mx ix))
    rw [inv_mul_cancel_left₀ ns] at z
    exact z
  apply o
  refine ⟨?_,?_⟩
  · rw [X,div_eq_mul_inv]
    exact O.toSubring.mul_mem (reg _ (intrinsic_jets h 0).1 g.memk) g.ik
  rw [torsion]
  exact O.toSubring.sub_mem g.integral.1 (O.toSubring.mul_mem g.integral.2
    (reg _ (wMem h) g.mw))

end

section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


theorem Place.adjust (g : Place h O) (ms : s∈intrinsic h) (ns : s≠0) (ss : Reduces O s 0)
    (lg : LogW1e h O s) (all : Still75 h O s)
    (sl : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t,
      Reduces O (s*δ z/z) t → PosIW1i (-t)) :
    ∃ E, Clock h O E := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,rv⟩ := EqualAD.datum _ (lg _ ms)
  obtain ⟨q,p,hq⟩ := sl _ ms ns ss v rv
  rw [mul_div_cancel_left₀ _ ns] at rv
  let a : ℂ := -1/(q:ℂ)
  have nq : (q:ℂ)≠0 := by exact_mod_cast p.ne'
  have na : turn a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) nq)
  have ct := g.co.specialize a
  have ac : putConstant g.co a = -1/(q:ResidueField O) := by
    rw [show a= -1/(q:ℂ) from rfl,map_div₀,map_neg,map_one,map_ratCast]
  have cd : δ (turn a)=0 := Derivation.map_algebraMap _ _
  refine ⟨turn a*s,g.co,mul_mem ((intrinsic h).algebraMap_mem _) ms,
    ?_,mul_ne_zero na ns,?_,?_,?_,?_⟩
  · rw [mul_comm];exact smulW1f ss (g.co a)
  · intro z mz
    rw [mul_assoc,mul_div_assoc]
    exact O.toSubring.mul_mem (g.co a) (lg z mz)
  · intro z mz iz
    rw [mul_assoc,mul_comm]
    exact smulW1f (all z mz iz) (g.co a)
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,cd,mul_zero,add_zero]
    convert ct.mul rv using 1
    have hv : v= -(q:ResidueField O) := neg_eq_iff_eq_neg.mp hq
    rw [ac,hv]
    have nq : (q:ResidueField O)≠0 := by exact_mod_cast p.ne'
    field_simp
  intro z mz nz sz d dz
  obtain ⟨w,rw⟩ := EqualAD.datum _ (lg _ mz)
  obtain ⟨t,pt,ht⟩ := sl _ mz nz sz w rw
  rw [mul_assoc,mul_div_assoc] at dz
  have h := dz.unique (ct.mul rw)
  refine ⟨t/q,div_pos pt p,?_⟩
  have hw : w= -(t:ResidueField O) := neg_eq_iff_eq_neg.mp ht
  rw [h,ac,Rat.cast_div,hw]
  ring

theorem Place.clock (g : Place h O) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (o : ¬(X h∈O ∧ torque h∈O)) : ∃ E, Clock h O E := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,gen⟩ := generator h closed
  obtain ⟨z,mz,out⟩ : ∃ z, z∈intrinsic h ∧ z∉O := by
    by_cases ix : X h∈O
    · exact ⟨_,torsion_mem h,fun t => o ⟨ix,t⟩⟩
    exact ⟨_,frame_x h,ix⟩
  have nz : z≠0 := fun e => out (e.symm ▸ O.zero_mem)
  have nd : δ z≠0 := by
    intro e
    obtain ⟨c,hc⟩ := (constant_iff _).mp e
    exact out (by rw [hc];exact g.co c)
  let s := z/δ z
  have ms : s∈intrinsic h := div_mem mz (intrinsic_stable h _ mz)
  have ns : s≠0 := div_ne_zero nz nd
  have rel : s*δ z/z=1 := by unfold s;field_simp
  obtain ⟨lg,all⟩ := pole_clockW0 gen rank g.co mz out
    (show s*δ z/z∈O by rw [rel];exact O.one_mem)
  have ss := (small_iff ns).mpr (g.pole_condition o ns all)
  have fin := pole_finiteW0 gen rank g.co mz out
  have inc0 (x : K) (hx : x∈(⊥ : IntermediateField ℂ K)) : x∈O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact g.co c
  have de (x : K) (hx : x∈(⊥ : IntermediateField ℂ K)) : Reduces O (s*δ x) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (s*δ (z⁻¹)/z⁻¹) (-1) := by
    rw [show s*δ (z⁻¹)/z⁻¹ = -(s*δ z/z) by
      rw [Derivation.leibniz_inv,smul_eq_mul];field_simp; ring, rel]
    exact (Reduces.one O).neg
  have sz : Reduces O z⁻¹ 0 := (small_iff (inv_ne_zero nz)).mpr (by rwa [inv_inv])
  apply g.adjust ms ns ss lg all
  intro u mu nu su t rt
  exact posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero nz) sz
    rfl de lg all dt mu nu su rt)

end

section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


noncomputable def descend (j v : ℕ) : ℕ → Expr68 :=
  @Nat.rec (fun _ => Expr68) (.atom v)
    (fun i f => .mul (.add (.atom j) (.neg (.lit i))) f)

noncomputable def project (j : ℕ) : Expr68 :=
  if j<18 then .atom j else if j<22 then descend 32 18 (j-18) else
  if j<26 then descend 33 22 (j-22) else
  if j<28 then .lit 0 else if j<32 then .atom j else .lit 0

theorem reduce (co : ConstantsIn O) (φ : ℕ → K) (ρ : ℕ → ResidueField O)
    (at0 : ∀ j, Reduces O (φ j) ((project j).read ρ)) (p : Expr68) :
    Reduces O (p.read φ) (p.read (fun j => (project j).read ρ)) := by
  induction p with
  | atom j => exact at0 j
  | lit n =>
    change Reduces O (n:K) (n:ResidueField O)
    simpa only [map_natCast] using co.specialize (n:ℂ)
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

theorem read (co : ConstantsIn O) {φ : ℕ → K} {ρ : ℕ → ResidueField O}
    (at0 : ∀ j, Reduces O (φ j) ((project j).read ρ)) {p q : Expr68}
    (zero : p.read φ=0) (ok : equal68 project p q=true) :
    q.read ρ=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have h := reduce co φ ρ at0 p
  rw [expr_equal68 ρ project p q ok,zero] at h
  exact h.unique (Reduces.zero O)

end

section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {γ v S M : K} {a b w : ResidueField O}

structure ReadAt (h : Ready u m) (O : ValuationSubring K) (E γ z : K)
    (d w : ResidueField O) : Prop where
  mg : γ∈intrinsic h
  ng : γ ≠ 0
  mz : z∈intrinsic h
  dg : Reduces O (E*δ γ/γ) (-d)
  value : Reduces O (γ*z) w

theorem ReadAt.next (a : ReadAt h O E γ z d w) (g : Clock h O E) :
    ReadAt h O E (γ*E) (δ z) (d-1) (d*w) := by
  have ne := g.ne
  have ng := a.ng
  refine ⟨mul_mem a.mg g.me,mul_ne_zero ng ne,intrinsic_stable h _ a.mz,?_,
    jetW1i h g.still a.mg ng a.mz a.dg a.value⟩
  convert a.dg.add g.de using 1
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  ring

theorem ReadAt.run (g : Clock h O E) (ρ : ℕ → ResidueField O) (p q j : ℕ)
    (a : ReadAt h O E γ z (ρ p) (ρ q)) :
    ReadAt h O E (γ*E^j) (δ^[j] z) (ρ p - j) ((descend p q j).read ρ) := by
  induction j with
  | zero =>
    change ReadAt h O E (γ*E^0) (δ^[0] z) (ρ p-(↑(0:ℕ):ResidueField O)) (ρ q)
    simpa only [pow_zero,mul_one,Function.iterate_zero_apply,Nat.cast_zero,sub_zero] using a
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc,Nat.cast_succ,←sub_sub]
    have t : (descend p q (j+1)).read ρ = (ρ p - j)*(descend p q j).read ρ := by
      rw [sub_eq_add_neg];rfl
    rw [t]
    exact ih.next g

theorem ratios (g : Clock h O E) (ρ : ℕ → ResidueField O) (p q j : ℕ)
    (ms : S∈intrinsic h) (ns : S≠0) (mz : z∈intrinsic h)
    (ds : Reduces O (E*δ S/S) (ρ p)) (vz : Reduces O (z/S) (ρ q)) :
    Reduces O (E^j*δ^[j] z/S) ((descend p q j).read ρ) := by
  have u : ReadAt h O E S⁻¹ z (ρ p) (ρ q) := by
    refine ⟨inv_mem ms,inv_ne_zero ns,mz,?_,by rwa [mul_comm,←div_eq_mul_inv]⟩
    rw [show E*δ S⁻¹/S⁻¹ = -(E*δ S/S) by
      rw [Derivation.leibniz_inv,smul_eq_mul];field_simp;ring]
    exact ds.neg
  have t := (ReadAt.run g ρ p q j u).value
  rwa [mul_assoc,mul_comm S⁻¹,←div_eq_mul_inv] at t

end

section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {γ v S M : K} {a b w A T U Q : ResidueField O}
variable {σ : ℕ → K} {ρ : ℕ → ResidueField O}

structure Raw (O : ValuationSubring K) (σ : ℕ → K) (x t : K) : Prop where
  low : ∀ j, j<18 ∨ 30≤j → σ j∈O
  tail : ∀ j, 32≤j → σ j=0
  first : ∀ j, 18≤j → j<22 → σ j=δ^[j-18] x
  second : ∀ j, 22≤j → j<26 → σ j=δ^[j-22] t

structure Probe (O : ValuationSubring K) (σ : ℕ → K) (E S M : K)
    (A T d y U Q : ResidueField O) (ρ : ℕ → ResidueField O) : Prop where
  lead0 : Reduces O (σ 0) (ρ 0)
  lead2 : Reduces O (σ 2) (ρ 2)
  lead30 : Reduces O (σ 30) (ρ 30)
  x : ρ 18=A
  t : ρ 22=T
  l : ρ 32=d
  m : ρ 33=y
  u : ρ 28=U
  q : ρ 29=Q
  project_at : ∀ j, Reduces O (applyScale σ E S M j) ((project j).read ρ)

theorem Raw.sample (src : Raw O σ x z) (g : Clock h O E)
    (mx : x∈intrinsic h) (mz : z∈intrinsic h)
    (ms : S∈intrinsic h) (ns : S≠0)
    (mm : M∈intrinsic h) (nm : M≠0)
    (sis : Reduces O S⁻¹ 0) (ses : Reduces O (E*S) 0)
    (ds : Reduces O (E*δ S/S) d) (dm : Reduces O (E*δ M/M) y)
    (vx : Reduces O (x/S) A) (vz : Reduces O (z/M) T)
    (vu : Reduces O (M/S) U) (vq : Reduces O (E/M) Q) :
    ∃ ρ, Probe O σ E S M A T d y U Q ρ := by
  have aux (j : ℕ) : ∃ w, Reduces O (if j<18 ∨ 30≤j then σ j else 0) w := by
    apply EqualAD.datum
    split
    · exact src.low j ‹_›
    exact O.zero_mem
  choose ψ hψ using aux
  have low (j : ℕ) (l : j<18 ∨ 30≤j) : Reduces O (σ j) (ψ j) := by
    have p := hψ j
    rwa [if_pos l] at p
  let ρ : ℕ → ResidueField O := fun j =>
    if j=18 then A else if j=22 then T else if j=32 then d else if j=33 then y else
    if j=28 then U else if j=29 then Q else ψ j
  refine ⟨ρ,low 0 (by decide),low 2 (by decide),low 30 (by decide),rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j
  by_cases h₁ : j<18
  · rw [applyScale,if_pos h₁,project,if_pos h₁]
    change Reduces O (σ j) (ρ j)
    dsimp only [ρ]
    split_ifs <;> first | exact low j (.inl h₁) | omega
  by_cases h₂ : j<22
  · rw [applyScale,if_neg h₁,if_pos h₂,project,if_neg h₁,if_pos h₂,src.first j (by omega) h₂]
    exact ratios g ρ 32 18 _ ms ns mx ds vx
  by_cases h₃ : j<26
  · rw [applyScale,if_neg h₁,if_neg h₂,if_pos h₃,project,if_neg h₁,if_neg h₂,if_pos h₃,
      src.second j (by omega) h₃]
    exact ratios g ρ 33 22 _ mm nm mz dm vz
  by_cases h₄ : j<32
  · have lj : 26≤j := by omega
    interval_cases j
    · change Reduces O S⁻¹ (↑(0:ℕ):ResidueField O)
      rwa [Nat.cast_zero]
    · change Reduces O (E*S) (↑(0:ℕ):ResidueField O)
      rwa [Nat.cast_zero]
    · exact vu
    · exact vq
    · exact low 30 (by decide)
    exact low 31 (by decide)
  have e : applyScale σ E S M j=σ j := by
    unfold applyScale
    split_ifs <;> first | rfl | omega
  have q : project j=.lit 0 := by
    unfold project
    split_ifs <;> first | rfl | omega
  rw [e,q,src.tail j (by omega)]
  change Reduces O 0 (↑(0:ℕ):ResidueField O)
  rw [Nat.cast_zero]
  exact Reduces.zero O

end

section

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {F : Type} [Field F] [CharZero F]
variable {c i l a b t v q y' : F}

theorem negatives (pl : PosIW1i (-l)) : l≠0 ∧ l-1≠0 ∧ 2*l-1≠0 := by
  obtain ⟨u,pu,h⟩ := pl
  have d : l= -(u:F) := neg_eq_iff_eq_neg.mp h
  have h1 : ((-u-1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by linarith)
  have h2 : ((2*(-u)-1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by linarith)
  push_cast at h1 h2
  rw [d]
  exact ⟨neg_ne_zero.mpr (Rat.cast_ne_zero.mpr pu.ne'),h1,h2⟩

theorem isotropic (na : c≠0) (pl : PosIW1i (-l))
    (one : a=1 ∨ b=1)
    (r : 16*c*(a^2*l*(2*l-1)+b^2*l*(2*l-1))=0) :
    a≠0 ∧ (-b/a)^2= -1 := by
  obtain ⟨nl,_,nt⟩ := negatives pl
  have v : 16*c*(l*(2*l-1))*(a^2+b^2)=0 := by linear_combination r
  have z := (mul_eq_zero.mp v).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) na) (mul_ne_zero nl nt))
  have nx : a≠0 := by
    intro h
    rw [h] at one z
    rcases one with o|o
    · exact zero_ne_one o
    rw [o] at z
    norm_num at z
  refine ⟨nx,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 nx)]
  linear_combination z

theorem stopFar (pl : PosIW1i (-l)) (py : PosIW1i (y'-l)) (pq : PosIW1i (1-y'))
    (f : i*l*(l-1)*0*t^2+4*(l-y')*(l+y'-1)*(l+y'-2)*1=0) : False := by
  have a : l-y'≠0 := by
    intro e
    exact nonzeroIW1i py (by linear_combination -e)
  obtain ⟨p,hp,ep⟩ := pl
  obtain ⟨q,hq,eq⟩ := pq
  have b : l+y'-1≠0 := by
    intro e
    have n : ((p+q:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    rw [Rat.cast_add] at n
    exact n (by linear_combination -ep-eq-e)
  have c : l+y'-2≠0 := by
    intro e
    have n : ((p+q+1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at n
    exact n (by linear_combination -ep-eq-e)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:F)≠0) a) b) c
  linear_combination f

theorem stopNear (pl : PosIW1i (-l)) (nt : t≠0) (si : i^2= -1)
    (f : -4*i*(l+1)*(l+1-1)*v+l*1*t^2=0)
    (g : i*l*(l-1)*1*t^2+4*(l-1)*(l+1-1)*(l+1-2)*v=0) : False := by
  obtain ⟨nl,n1,_⟩ := negatives pl
  have a : l*(t^2-4*i*(l+1)*v)=0 := by linear_combination f
  have b : l*(l-1)*(i*t^2+4*(l-1)*v)=0 := by linear_combination g
  have u := (mul_eq_zero.mp a).resolve_left nl
  have w := (mul_eq_zero.mp b).resolve_left (mul_ne_zero nl n1)
  have h : v=0 := by linear_combination (i*u-w+4*(l+1)*v*si)/8
  rw [h,mul_zero,sub_zero] at u
  exact pow_ne_zero 2 nt u

end

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
