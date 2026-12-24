import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeCollarsDisjoint
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualTrimmedInteriorNonempty
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.FiniteInjectiveOuterEnergyBudget
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualCallerCellWeakEnergy

/-! The ENTIRE actual native-boundary family receives genuine outer unit
cells, and their SUM of physical energies is bounded by the SAME trimmed
fundamental-domain energy with coefficient ONE. No boundary-count factor,
disjointness field or sum-energy hypothesis is introduced. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_all_native_outer_energy_sum (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy) :
    let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    ∃ lo hi : B → ℝ,
      (∀ k : B, ((lo k = R k ∧ hi k = R k + 1) ∨
          (lo k = -(R k + 1) ∧ hi k = -R k)) ∧
        ((actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2).symm ''
          (Ioo (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆
            interior (actualTrimmedPieceDomain Gamma F z b))) ∧
      (∑' k : B, ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (ell k)
        (framedFermiWeakGradientX (actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2)
          (ell k) gx gy)
        (framedFermiWeakGradientY (actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2)
          (ell k) gx gy) p) ∂modeCellMeasure (lo k) (hi k)) ≤
        domainGradientEnergy (pieceGroup Gamma F z)
          (actualTrimmedPieceDomain Gamma F z b) gx gy := by
  classical
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  have hex (k : B) : ∃ lo hi : ℝ,
      (((lo = R k ∧ hi = R k + 1) ∨ (lo = -(R k + 1) ∧ hi = -R k)) ∧
        (e k).symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior C) ∧
      (∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (ell k / 2))) := by
    have hell : 0 < ell k := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
    have hbk : ell k < b := hb (lift k).val.1.val (lift k).val.1.property
    have hR : 0 < R k := physicalTrimmingRadius_pos _ b hell hbk
    have hwid := physical_trimming_outer_unit_lt_standard _ b hell hbk hsmall
    obtain hp | hn := actual_native_boundary_trimmed_outer_unit Gamma F hs hd z hz k b hb hsmall
    · refine ⟨R k, R k + 1, ⟨Or.inl ⟨rfl, rfl⟩, hp⟩, ?_⟩
      intro r hr
      rw [abs_of_pos (by linarith [hr.1])]
      exact hr.2.trans_lt hwid
    · refine ⟨-(R k + 1), -R k, ⟨Or.inr ⟨rfl, rfl⟩, hn⟩, ?_⟩
      intro r hr
      rw [abs_of_neg (by linarith [hr.2])]
      exact (by linarith [hr.1] : -r ≤ R k + 1).trans_lt hwid
  let lo := fun k => Classical.choose (hex k)
  let hi := fun k => Classical.choose (Classical.choose_spec (hex k))
  have hspec (k : B) := Classical.choose_spec (Classical.choose_spec (hex k))
  let S (k : B) := (e k).symm '' (Ioo (lo k) (hi k) ×ˢ Ico (0 : ℝ) 1)
  have hm (k : B) : MeasurableSet (S k) := (e k).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hinside (k : B) : S k ⊆ interior C :=
    (image_mono (prod_mono Subset.rfl (subset_univ _))).trans (hspec k).1.2
  have hinj (k : B) : InjOn (OrbitSurface.projection K) (S k) :=
    (actual_child_lift_closed_cell_projection_inj Gamma F z (lift k).val.1.val
      (lift k).val.2 (hs _ (lift k).val.1.property) (lo k) (hi k) (hspec k).2).mono
        (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hstd (k : B) : OrbitSurface.projection K '' S k ⊆
      OrbitSurface.projection K '' ((e k).symm ''
        {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh (ell k / 2))}) := by
    apply image_mono
    apply image_mono
    intro p hp
    exact (hspec k).2 p.1 ⟨hp.1.1.le, hp.1.2.le⟩
  have hdisj : Pairwise (fun k l : B => Disjoint
      (OrbitSurface.projection K '' S k) (OrbitSurface.projection K '' S l)) := by
    intro k l hkl
    exact (actual_all_native_standard_collar_images_pairwise Gamma F hs hd z hz hkl).mono
      (hstd k) (hstd l)
  refine ⟨lo, hi, fun k => (hspec k).1, ?_⟩
  let := finite_cut_boundary_components Gamma F hs hd z hz
  let := Fintype.ofFinite B
  rw [tsum_fintype]
  have hsum := finite_injective_piece_energy_sum_le K C
    (actualTrimmedPieceDomain_invariant Gamma F z b)
    (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall)
    u gx gy hw Finset.univ S (fun k _ => hm k) (fun k _ => hinside k)
    (fun k _ => hinj k) (fun k _ l _ hkl => hdisj hkl)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro k _hk
  exact (actual_lift_open_cell_weak_energy_eq Gamma (lift k).val.1.val
    (lift k).val.2 (lo k) (hi k) gx gy).symm

end WP.V5.Stage1.FermiCollar
