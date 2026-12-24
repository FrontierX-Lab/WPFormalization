import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.ActualPhysicalCellSquareMass

/-! SAME internally selected actual outer strips control BOTH total weak
energy and total centered L2 mass, for every complex center, with no physical
boundary-count multiplier. The original finite native family is not truncated. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_all_native_outer_centered_mass_sum (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy) :
    let K := pieceGroup Gamma F z
    let C := actualTrimmedPieceDomain Gamma F z b
    let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let hI := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
    let f := fun k : B => (domainPlaneLift K C hI u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
    let dx := fun k : B => framedFermiWeakGradientX (A k) (ell k) gx gy
    let dy := fun k : B => framedFermiWeakGradientY (A k) (ell k) gx gy
    ∃ lo hi : B → ℝ,
      (∀ k : B, ((lo k = R k ∧ hi k = R k + 1) ∨
          (lo k = -(R k + 1) ∧ hi k = -R k)) ∧
        ((actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2).symm ''
          (Ioo (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ interior C)) ∧
      (∑' k : B, ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p)
        ∂modeCellMeasure (lo k) (hi k)) ≤ domainGradientEnergy K C gx gy ∧
      ∀ a : ℂ, (∑' k : B, ∫⁻ p, ENNReal.ofReal
        (ell k * Real.cosh p.1 * ‖f k p - a‖ ^ 2) ∂modeCellMeasure (lo k) (hi k)) ≤
          quotientCenteredSquareMass K C u a := by
  classical
  dsimp only
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let hI := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  let base := basePoint C hI
  let f := fun k : B => (domainPlaneLift K C hI u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
  obtain ⟨lo, hi, hspec, henergy⟩ := actual_all_native_outer_energy_sum
    Gamma F hs hd z hz b hb hsmall u gx gy hw
  refine ⟨lo, hi, hspec, henergy, ?_⟩
  intro a
  have hwidth (k : B) (r : ℝ) (hr : r ∈ Icc (lo k) (hi k)) :
      |r| < Real.arsinh (1 / Real.sinh (ell k / 2)) := by
    have hell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
    have hbk := hb (lift k).val.1.val (lift k).val.1.property
    have hR := physicalTrimmingRadius_pos (ell k) b hell hbk
    have hwid := physical_trimming_outer_unit_lt_standard (ell k) b hell hbk hsmall
    apply lt_of_le_of_lt _ hwid
    rcases (hspec k).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let S (k : B) := (e k).symm '' (Ioo (lo k) (hi k) ×ˢ Ico (0 : ℝ) 1)
  have hm (k : B) : MeasurableSet (S k) := (e k).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hin (k : B) : S k ⊆ C :=
    (image_mono (prod_mono Subset.rfl (subset_univ _))).trans
      ((hspec k).2.trans interior_subset)
  have hinj (k : B) : InjOn (OrbitSurface.projection K) (S k) :=
    (actual_child_lift_closed_cell_projection_inj Gamma F z (lift k).val.1.val
      (lift k).val.2 (hs _ (lift k).val.1.property) (lo k) (hi k) (hwidth k)).mono
        (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hstd (k : B) : OrbitSurface.projection K '' S k ⊆
      OrbitSurface.projection K '' ((e k).symm ''
        {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh (ell k / 2))}) := by
    apply image_mono
    apply image_mono
    intro p hp
    exact hwidth k p.1 ⟨hp.1.1.le, hp.1.2.le⟩
  have hdis (k l : B) (hkl : k ≠ l) : Disjoint
      (OrbitSurface.projection K '' S k) (OrbitSurface.projection K '' S l) :=
    (actual_all_native_standard_collar_images_pairwise Gamma F hs hd z hz hkl).mono
      (hstd k) (hstd l)
  have hfun (k : B) (p : Plane) : f k p = u (projection K C base ((e k).symm p)) :=
    (actual_domain_Fermi_pullback_value K C hI u (A k) (ell k) p).trans
      (congrArg (fun Z : ℍ => u (projection K C base Z))
        (actualCutLiftFermiChart_symm_frame Gamma (lift k).val.1.val (lift k).val.2 p).symm)
  let := finite_cut_boundary_components Gamma F hs hd z hz
  let := Fintype.ofFinite B
  have hmass := finite_domain_injective_mass_sum_le K C
    (actualTrimmedPieceDomain_invariant Gamma F z b)
    (actualTrimmedPieceDomain_closed Gamma F z b) base Finset.univ S (fun k _ => hm k)
    (fun k _ => hin k) (fun k _ => hinj k) (fun k _ l _ hkl => hdis k l hkl)
    (fun q => ENNReal.ofReal (‖u q - a‖ ^ 2))
    (((hu.aestronglyMeasurable.aemeasurable.sub_const a).norm.pow_const 2).ennreal_ofReal)
  rw [tsum_fintype]
  convert hmass using 1
  · apply Finset.sum_congr rfl
    intro k _hk
    rw [actual_lift_open_cell_square_mass_eq Gamma (lift k).val.1.val (lift k).val.2
      (lo k) (hi k) (fun Z => u (projection K C base Z)) a]
    apply lintegral_congr_ae
    filter_upwards with p
    exact congrArg (fun q : ℂ => ENNReal.ofReal (ell k * Real.cosh p.1 * ‖q - a‖ ^ 2))
      (hfun k p)
  · rfl

end WP.V5.Stage1.FermiCollar
