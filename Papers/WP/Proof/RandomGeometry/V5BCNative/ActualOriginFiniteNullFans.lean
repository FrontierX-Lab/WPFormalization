import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWidthOneNullFold

/-! The original null fan has finitely many adjacent triangles in one cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The physical adjacent pairs with first coordinate in one half-open period
form a finite set. Each adjacent pair has a representative in that set. -/
theorem actual_origin_null_fan_period_pairs (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    let A : Set (ℝ × ℝ) := {v | v.1 ∈ E ∧ v.2 ∈ E ∧ v.1 < v.2 ∧
      ∀ c ∈ E, ¬ (v.1 < c ∧ c < v.2)}
    let F := {v ∈ A | v.1 ∈ Ico (0 : ℝ) 1}
    F.Finite ∧ ∀ v ∈ A, ∃ n : ℤ, (v.1 + (n : ℝ),v.2 + (n : ℝ)) ∈ F := by
  intro E A F
  have hPeriod (x : ℝ) (hx : x ∈ E) (n : ℤ) : x + (n : ℝ) ∈ E :=
    actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r x hx n
  have hWidth (v : ℝ × ℝ) (hv : v ∈ A) : v.2 ≤ v.1 + 1 := by
    apply le_of_not_gt
    intro h
    have hE : v.1 + 1 ∈ E := by simpa only [Int.cast_one] using hPeriod v.1 hv.1 1
    exact hv.2.2.2 (v.1 + 1) hE ⟨lt_add_one _,h⟩
  refine ⟨?_,?_⟩
  · have h₁ : (E ∩ Icc 0 1).Finite :=
      actual_origin_null_contact_abscissas_finite_on_interval Γ P Q p hp hP r hr 0 1
    have h₂ : (E ∩ Icc 0 2).Finite :=
      actual_origin_null_contact_abscissas_finite_on_interval Γ P Q p hp hP r hr 0 2
    apply (h₁.prod h₂).subset
    intro v hv
    obtain ⟨⟨ha,hb,hab,hAdj⟩,hNorm⟩ := hv
    exact ⟨⟨ha,hNorm.1,hNorm.2.le⟩,
      ⟨hb,hNorm.1.trans hab.le,(hWidth v ⟨ha,hb,hab,hAdj⟩).trans (by linarith only [hNorm.2])⟩⟩
  · intro v hv
    obtain ⟨ha,hb,hab,hAdj⟩ := hv
    let n : ℤ := -⌊v.1⌋
    refine ⟨n,⟨hPeriod v.1 ha n,hPeriod v.2 hb n,add_lt_add_left hab _,?_⟩,?_⟩
    · intro c hc hcI
      have hC := hPeriod c hc (-n)
      exact hAdj (c + ((-n : ℤ) : ℝ)) hC (by
        rw [Int.cast_neg]
        exact ⟨by linarith only [hcI.1],by linarith only [hcI.2]⟩)
    · dsimp only [n]
      rw [Int.cast_neg]
      exact ⟨by linarith only [Int.floor_le v.1],by linarith only [Int.lt_floor_add_one v.1]⟩

/-- One original positive contact orbit is equivalent to a unique contact
abscissa in the fixed physical half-open period. -/
theorem actual_origin_null_single_orbit_iff_unique_period_contact (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hNe : (actualOriginNullContactAbscissas Γ P Q r).Nonempty) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ a ∈ E, ∀ b ∈ E, ∃ n : ℤ, b = a + (n : ℝ)) ↔
      ∃! x : ℝ, x ∈ E ∩ Ico (0 : ℝ) 1 := by
  intro E
  let T := E ∩ Ico (0 : ℝ) 1
  let N (x : ℝ) := x + ((-⌊x⌋ : ℤ) : ℝ)
  have hNorm (x : ℝ) (hx : x ∈ E) : N x ∈ T := by
    refine ⟨actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r x hx (-⌊x⌋),?_⟩
    dsimp only [N]
    rw [Int.cast_neg]
    exact ⟨by linarith only [Int.floor_le x],by linarith only [Int.lt_floor_add_one x]⟩
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hNe
    refine ⟨N x,hNorm x hx,fun y hy => ?_⟩
    have hN := hNorm x hx
    obtain ⟨n,hn⟩ := h (N x) hN.1 y hy.1
    have hLow : (-1 : ℝ) < (n : ℝ) := by linarith only [hn,hy.2.1,hN.2.2]
    have hHigh : (n : ℝ) < 1 := by linarith only [hn,hy.2.2,hN.2.1]
    have hL : (-1 : ℤ) < n := by exact_mod_cast hLow
    have hH : n < 1 := by exact_mod_cast hHigh
    have h0 : n = 0 := by omega
    simpa only [h0,Int.cast_zero,add_zero] using hn
  · rintro ⟨x,hx,hUnique⟩ a ha b hb
    have hN : N a = N b := (hUnique (N a) (hNorm a ha)).trans (hUnique (N b) (hNorm b hb)).symm
    refine ⟨⌊b⌋ - ⌊a⌋,?_⟩
    dsimp only [N] at hN
    rw [Int.cast_neg,Int.cast_neg] at hN
    rw [Int.cast_sub]
    linarith only [hN]

end WP.V5.Brownian.BC
