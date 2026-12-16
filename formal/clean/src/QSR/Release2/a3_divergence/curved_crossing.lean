import QSR.Release2.a3_divergence.curved_geometry
import QSR.Release2.a3_divergence.physical_cutoff

/-! Local continuation from an actual open side of a curved hypersurface.
All three functions, the full fourth-order principal parts and the complete
lower jet tensor are measured in Cartesian coordinates. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.Target QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric Filter
open scoped Topology

theorem local_system_crossing (A : MatrixField) (sym : Symmetric A) (U : VectorField) (ψ : Smooth) (y : V)
    {σ c H : ℝ} (sign : σ=1 ∨ σ= -1) (reg : grad ψ.value y≠0)
    (cp : 0<c) (ell : ∀ ξ : V,c*normSq ξ≤principal A y ξ) (hn : 0≤H)
    (system : ∀ᶠ x in 𝓝 y,pointProduct3 A U x≤H*pointMass3 U x)
    (known : ∀ᶠ x in 𝓝 y,σ*(ψ x-ψ y)<0 → ∀ i,U i x=0) :
    ∀ᶠ x in 𝓝 y,∀ i,U i x=0 := by
  obtain ⟨ρ,a,C,T,k,b,φ,rp,ap,cp',kn,small,gap,pde,high,est⟩ :=
    front_packet A sym U ψ y sign reg cp ell hn system known
  let b₁ := (b+φ 0)/2
  have g : b<b₁ := by dsimp [b₁]; linarith
  have yhigh : b₁<φ 0 := by dsimp [b₁];linarith
  let Ar := rescaleMatrix A y ρ
  let u := rescaleFields U y ρ
  obtain ⟨f,e,fc,sub,core,ec,elow,allx⟩ := physical_cutoff Ar u φ (closedBall 0 (2*a)) ap g kn
    (fun _ h => h) pde high
  let G := fun i => hessianOperator Ar (lap (f i))
  have gc (i : Fin 3) : CS (G i) := by
    have lc : CS (lap (f i)) := CS_total fun j => CS_D (CS_D (fc i) j) j
    exact CS_total fun j => CS_total fun l => CS_mul_left (CS_D (CS_D lc l) j)
  have van := system_high_zero φ f G e fc gc ec cp' small
    (fun x hx => le_of_not_ge (fun h => hx (elow x h)))
    allx (fun t ht i => est (f i) (fc i) (sub i) t ht)
  have v : ∀ᶠ z in 𝓝 (0:V),∀ i,U i (y+ρ•z)=0 := by
    filter_upwards [continuousAt_const.eventually_lt φ.regular.continuous.continuousAt yhigh,eventually_all.mpr core] with z hz cz
    intro i
    exact (cz i).symm.trans (van z hz i)
  have inv : Continuous (fun x : V => ρ⁻¹ • (x-y)) := continuous_const.smul (continuous_id.sub continuous_const)
  have tend : Tendsto (fun x : V => ρ⁻¹ • (x-y)) (𝓝 y) (𝓝 0) := by simpa using (inv.continuousAt (x:=y)).tendsto
  filter_upwards [tend.eventually v] with x hx
  have iden : y+ρ•(ρ⁻¹ • (x-y))=x := by rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]; abel
  simpa only [iden] using hx

#print axioms local_system_crossing
end QSR.Divergence
