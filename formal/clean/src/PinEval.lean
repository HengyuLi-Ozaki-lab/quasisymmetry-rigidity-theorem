import PinArclength

/-! Exact evaluation of the two scalar rows on the permanent branch.
No division by the velocity or a component of the pressure data. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm

variable (c : Coeff) (k d : ℝ)

def tr := c.p 1*(1/k^2-c.b*k^2/c.a+d^2/c.a^2)+d*k*((3-2*c.p 0)/c.a+2*c.b*c.p 2/c.a^2)
def rem := -c.K + 3*c.l - c.b*c.l^2/2 + c.b*d*k*c.p 1/c.a +
  (c.a*c.b*c.l/2-c.a-c.b*c.p 2)/k^2 + k^2*(c.b^2*c.l/2-c.b*c.p 0-c.b) +
  d^2*(c.b*c.l/(2*c.a)-1/c.a-c.b*c.p 2/c.a^2)

set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

private theorem pe_t2 (ha : c.a ≠ 0) (hk : k ≠ 0) :
    t₂ c (data c k d) = 0 := by
  unfold t₂
  simp only [Lead.k,Lead.d,j,data]
  field_simp; ring

private theorem pe_tau (ha : c.a ≠ 0) (hk : k ≠ 0) :
    tau c (data c k d) = c.l/2-c.a/k^2 := by
  unfold tau g
  simp only [Lead.k,j,e,en,data]
  field_simp; ring

private theorem pe_U (ha : c.a ≠ 0) (hk : k ≠ 0) :
    U₀ c (data c k d) = -d*c.l/(2*c.a) := by
  unfold U₀ tau g
  simp only [Lead.k,Lead.d,j,e,en,data]
  field_simp; ring

private theorem pe_V (ha : c.a ≠ 0) (hk : k ≠ 0) :
    V₀ c (data c k d) = c.l/(2*k)-c.b*k := by
  unfold V₀ tau g
  simp only [Lead.k,Lead.d,j,e,en,data]
  field_simp; ring

private theorem pe_v (ha : c.a ≠ 0) (hk : k ≠ 0) :
    V₁ c (data c k d) = c.l/(2*k) := by
  unfold V₁ V₀ tau g
  simp only [Lead.k,Lead.d,j,e,en,data]
  field_simp; ring

private theorem pe_w (ha : c.a ≠ 0) (hk : k ≠ 0) :
    W₁ c (data c k d) = -k*c.l/2 := by
  unfold W₁ W₀ tau g
  simp only [Lead.k,Lead.d,j,e,en,data]
  field_simp; ring

private theorem pe_Z (ha : c.a ≠ 0) (hk : k ≠ 0) :
    Z₁ c (data c k d) = 0 := by
  unfold Z₁
  simp only [Lead.k,Lead.d,j,data]
  field_simp; ring

private theorem pe_u0 (ha : c.a ≠ 0) (hk : k ≠ 0) :
    u₀ c (data c k d) = (c.p 0-1-c.b*c.l/2+c.l^2/(4*k^2)+d^2*c.l^2/(4*c.a^2))/(2*k) := by
  unfold u₀ U₀ V₁ V₀ tau g dt₀ t₁
  simp only [Lead.k,Lead.d,j,e,i,f,en,acc,data]
  field_simp; ring

private theorem pe_u1 (ha : c.a ≠ 0) (hk : k ≠ 0) :
    u₁ c (data c k d) = c.p 1/(2*k)+d*c.l^2/(4*c.a) := by
  unfold u₁ U₀ W₁ W₀ V₁ V₀ Z₁ tau g dt₁ t₂ t₀
  simp only [Lead.k,Lead.d,j,e,i,f,en,acc,data]
  field_simp; ring

private theorem pe_u2 (ha : c.a ≠ 0) (hk : k ≠ 0) :
    u₂ c (data c k d) = (c.p 2-c.a*c.l/2+k^2*c.l^2/4)/(2*k) := by
  unfold u₂ W₁ W₀ Z₁ tau g dt₂ t₁
  simp only [Lead.k,Lead.d,j,e,i,acc,en,data]
  field_simp; ring

theorem total_eq (ha : c.a ≠ 0) (hk : k ≠ 0) :
    total c (data c k d) = tr c k d := by
  unfold tr total rho M pre v₀ v₁ dw dg
  rw [pe_t2 c k d ha hk,
    pe_Z c k d ha hk,
    pe_U c k d ha hk,
    pe_v c k d ha hk,
    pe_w c k d ha hk,
    pe_tau c k d ha hk,
    pe_u0 c k d ha hk,
    pe_u1 c k d ha hk,
    pe_u2 c k d ha hk]
  simp only [Lead.k,Lead.d,j,e,i,f,data,en,acc,g]
  field_simp
  ring

theorem remainder_eq (ha : c.a ≠ 0) (hk : k ≠ 0) :
    remainder c (data c k d) = rem c k d := by
  have z : 2*c.a*j (data c k d)-2*Lead.d (data c k d)/Lead.k (data c k d) = 0 := by
    simp only [Lead.k,Lead.d,j,data]
    field_simp; ring
  rw [remainder,z,zero_mul,zero_div,add_zero]
  unfold rem xr x₀ v₀ v₁
  rw [pe_V c k d ha hk,
    pe_U c k d ha hk,
    pe_v c k d ha hk,
    pe_w c k d ha hk,
    pe_tau c k d ha hk,
    pe_u0 c k d ha hk,
    pe_u1 c k d ha hk,
    pe_u2 c k d ha hk]
  simp only [Lead.k,Lead.d,j,e,data,en]
  field_simp
  ring

end QSR.Integration.Ord.Lead.Perm
