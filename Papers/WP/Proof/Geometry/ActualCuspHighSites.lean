import Papers.WP.Proof.Geometry.ParabolicOrbitHighWindow
import Papers.WP.Proof.Geometry.FiniteRealHeightGap

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- A genuine finite one-period high-site set, an actually attained global
orbit-height maximum, and a proved positive gap from every other orbit height.
All objects are constructed from the original action and the actual core lift. -/
theorem exists_actual_high_window_gap (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    ∃ F : Finset Γ, (↑F : Set Γ) = highWindowSites Γ P q o ∧ 1 ∈ F ∧
      ∃ M : ℝ, ∃ b ∈ F, (P⁻¹ • (b • o)).im = M ∧ (P⁻¹ • o).im ≤ M ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ M / 2 ∧ ∀ a : Γ,
          (P⁻¹ • (a • o)).im ≤ M ∧
            ((P⁻¹ • (a • o)).im ≠ M → (P⁻¹ • (a • o)).im ≤ M - δ) := by
  classical
  let hf := highWindowSites_finite Γ o ho γ hγ P q hq hform
  let F := hf.toFinset
  have hF (a : Γ) : a ∈ F ↔ a ∈ highWindowSites Γ P q o := hf.mem_toFinset
  have h1 : (1 : Γ) ∈ F := (hF 1).mpr (one_mem_highWindowSites Γ P q o)
  let S := F.image (fun a : Γ => (P⁻¹ • (a • o)).im)
  have hc : (P⁻¹ • o).im ∈ S := by
    exact Finset.mem_image.mpr ⟨1, h1, by simp⟩
  obtain ⟨M, hMS, hcM, δ, hδpos, hδcap, hmax, hgap⟩ :=
    finite_real_max_gap S (P⁻¹ • o).im hc (P⁻¹ • o).im_pos
  obtain ⟨b, hb, hbM⟩ := Finset.mem_image.mp hMS
  refine ⟨F, hf.coe_toFinset, h1, M, b, hb, hbM, hcM, δ, hδpos, hδcap, ?_⟩
  intro a
  by_cases ha : (P⁻¹ • o).im / 2 ≤ (P⁻¹ • (a • o)).im
  · obtain ⟨n, hn, he⟩ := exists_reduced_highWindowSite Γ P γ q hq hform o a ha
    have hy : (P⁻¹ • (a • o)).im ∈ S :=
      Finset.mem_image.mpr ⟨γ ^ n * a, (hF _).mpr hn, he⟩
    have hle := hmax _ hy
    exact ⟨hle, fun hne => hgap _ hy (lt_of_le_of_ne hle hne)⟩
  · have hlo := lt_of_not_ge ha
    constructor
    · linarith [(P⁻¹ • o).im_pos]
    · intro _
      linarith

/-- The existing actual primitive-frame construction supplies the signed frame
and nonzero period; no frame existence or height-gap interface is assumed. -/
theorem exists_primitive_high_window_gap (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      ∃ F : Finset Γ, (↑F : Set Γ) = highWindowSites Γ P q o ∧ 1 ∈ F ∧
        ∃ M : ℝ, ∃ b ∈ F, (P⁻¹ • (b • o)).im = M ∧ (P⁻¹ • o).im ≤ M ∧
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ M / 2 ∧ ∀ a : Γ,
            (P⁻¹ • (a • o)).im ≤ M ∧
              ((P⁻¹ • (a • o)).im ≠ M → (P⁻¹ • (a • o)).im ≤ M - δ) := by
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ hγ
  exact ⟨P, q, hq, hform, exists_actual_high_window_gap Γ o ho γ hγ P q hq hform⟩

end WP.Geometry.HyperbolicDirichlet
