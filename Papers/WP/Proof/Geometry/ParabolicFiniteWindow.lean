import Papers.WP.Proof.Geometry.ActualCuspHighSites

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Three actual neighbouring periods of the constructed finite high window. -/
def threePeriodSites {G : Type*} [Group G] (γ : G) (F : Finset G) : Finset G := by
  classical
  exact F ∪ F.image (fun a => γ * a) ∪ F.image (fun a => γ⁻¹ * a)

/-- The same finite real sites together with the two actual strip neighbours. -/
def highTailFacets {G : Type*} [Group G] (γ : G) (F : Finset G) : Finset G := by
  classical
  exact insert γ (insert γ⁻¹ (threePeriodSites γ F))

theorem mem_highTailFacets_self {G : Type*} [Group G] (γ : G) (F : Finset G) :
    γ ∈ highTailFacets γ F := by
  classical
  simp [highTailFacets]

theorem mem_highTailFacets_inv {G : Type*} [Group G] (γ : G) (F : Finset G) :
    γ⁻¹ ∈ highTailFacets γ F := by
  classical
  simp [highTailFacets]

theorem subset_highTailFacets {G : Type*} [Group G] (γ : G) (F : Finset G) :
    F ⊆ highTailFacets γ F := by
  classical
  intro a ha
  simp only [highTailFacets, threePeriodSites, Finset.mem_insert, Finset.mem_union]
  exact Or.inr (Or.inr (Or.inl (Or.inl ha)))

/-- Every actual sufficiently high site in the neighbouring real periods
is one of the finitely constructed original group elements. -/
theorem mem_highTailFacets_of_near_high_site (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o : ℍ) (F : Finset Γ) (hF : (↑F : Set Γ) = highWindowSites Γ P q o)
    (a : Γ) (ha : (P⁻¹ • o).im / 2 ≤ (P⁻¹ • (a • o)).im)
    (hnear : |(P⁻¹ • (a • o)).re - (P⁻¹ • o).re| ≤ |q|) :
    a ∈ highTailFacets γ F := by
  classical
  rw [abs_le] at hnear
  by_cases hright : (P⁻¹ • o).re ≤ (P⁻¹ • (a • o)).re
  · apply subset_highTailFacets γ F
    change a ∈ (↑F : Set Γ)
    rw [hF]
    exact ⟨hright, by linarith [hnear.2], ha⟩
  · have hleft := lt_of_not_ge hright
    by_cases hp : 0 < q
    · have he := framed_orbit_zpow Γ P γ q hform o a 1
      simp only [zpow_one, Int.cast_one, one_mul] at he
      have hb : γ * a ∈ F := by
        change γ * a ∈ (↑F : Set Γ)
        rw [hF]
        change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
        rw [he]
        simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
        rw [abs_of_pos hp] at hnear ⊢
        exact ⟨by linarith [hnear.1], by linarith, ha⟩
      have hm : ∃ b ∈ F, γ⁻¹ * b = a := ⟨γ * a, hb, by group⟩
      simp only [highTailFacets, threePeriodSites, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr hm))
    · have hn : q < 0 := lt_of_le_of_ne (le_of_not_gt hp) hq
      have he := framed_orbit_zpow Γ P γ q hform o a (-1)
      simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at he
      have hb : γ⁻¹ * a ∈ F := by
        change γ⁻¹ * a ∈ (↑F : Set Γ)
        rw [hF]
        change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
        rw [he]
        simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
        rw [abs_of_neg hn] at hnear ⊢
        exact ⟨by linarith [hnear.1], by linarith, ha⟩
      have hm : ∃ b ∈ F, γ * b = a := ⟨γ⁻¹ * a, hb, by group⟩
      simp only [highTailFacets, threePeriodSites, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inr (Or.inl (Or.inr hm)))

end WP.Geometry.HyperbolicDirichlet
