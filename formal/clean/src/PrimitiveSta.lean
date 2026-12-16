import Final0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

variable {e x y : K}

theorem datum (i : x∈O) : ∃ u, Reduces O x u :=
  ⟨_,Reduces.self (O:=O) ⟨_,i⟩⟩

theorem regular (co : ConstantsIn O) (z : ℝ) : realInclusion z∈O := co (z:ℂ)

theorem numeral (co : ConstantsIn O) (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K)∈O := by
  simpa only [map_natCast] using co (n:ℂ)

theorem liftOrder (g : ClockW0j h O e 1) (i : x∈intrinsic h)
    (s : Reduces O x 0) (n : ℕ) (u : δ x/e^n∈O) : x/e^(n+1)∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra bad
  have nx : x≠0 := by intro y;rw [y,zero_div] at bad;exact bad O.zero_mem
  have t : Reduces O (e^(n+1)/x) 0 := by
    refine (small_iff (div_ne_zero (pow_ne_zero _ g.ne) nx)).mpr ?_
    rwa [inv_div]
  have a := smulW1f t u
  have b : Reduces O (e*δ x/x) 0 := by
    convert a using 1
    have ne := g.ne
    rw [pow_succ]
    field_simp
    ring
  exact nonzeroIW1i (g.strict _ i nx s _ b) (neg_zero)

theorem gain (g : ClockW0j h O e 1) (i : x∈intrinsic h)
    (s : Reduces O x 0) (n : ℕ) (t : y∈O) (b : δ x=e^n*y) :
    ∃ z∈O, x=e^(n+1)*z := by
  have p := liftOrder g i s n (by rw [b,mul_div_cancel_left₀ _ (pow_ne_zero _ g.ne)];exact t)
  exact ⟨_,p,(mul_div_cancel₀ _ (pow_ne_zero _ g.ne)).symm⟩

theorem small2 (g : ClockW0j h O e 1) (i : x∈intrinsic h)
    (s : Reduces O x 0) (d : δ x/e∈O) : x/e^2∈O := by
  exact liftOrder g i s 1 (by simpa only [pow_one] using d)

theorem m₂ (h : Ready u m) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K)∈intrinsic h := by
  simpa only [map_natCast] using (intrinsic h).algebraMap_mem (n:ℂ)

theorem d₂ (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n : K)=0 := by
  simpa only [map_natCast] using Derivation.map_algebraMap δ (n:ℂ)

theorem mem₁ {O : ValuationSubring K} {x : K} (i : x∈O) : x∈O.toSubring := i

theorem prod {O : ValuationSubring K} {x y : K} (i : x∈O) (j : y∈O) : x*y∈O :=
  O.toSubring.mul_mem i j

theorem sum {O : ValuationSubring K} {x y : K} (i : x∈O) (j : y∈O) : x+y∈O :=
  O.toSubring.add_mem i j

theorem dif {O : ValuationSubring K} {x y : K} (i : x∈O) (j : y∈O) : x-y∈O :=
  O.toSubring.sub_mem i j

theorem minus {O : ValuationSubring K} {x : K} (i : x∈O) : -x∈O := O.toSubring.neg_mem i

theorem pwr {O : ValuationSubring K} {x : K} {n : ℕ} (i : x∈O) : x^n∈O := O.pow_mem i n

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
