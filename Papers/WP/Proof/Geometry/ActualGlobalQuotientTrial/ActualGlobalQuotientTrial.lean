import Papers.WP.Proof.Geometry.ActualNativeTrialFamily.ActualAllNativeTrialEnergy
import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.ActualTrimmedL2FunctionExtension
import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.PhysicalFiniteCellL2
import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.ActualCallerCompactBand
import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.FiniteDisjointL2Glue

/-! The simultaneous original boundary trials are realized as ONE L2 function
on the SAME original caller quotient. All full inward bands agree pointwise
with the genuine local weak-H1 trials; off their union the trimmed function
is unchanged. The local TOTAL energy retains coefficient THREE. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_global_quotient_L2_trial (Gamma : Subgroup SL(2, ℝ))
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
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let f := fun k : B => (domainPlaneLift (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b)
      (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u ∘
        moebiusPlane (A k)) ∘ fermiPlane (ell k)
    let base : pieceDomain Gamma F z := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
    ∃ lo hi : B → ℝ, ∃ v dx dy : B → Plane → ℂ,
      ∃ U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ,
        MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)) ∧
        (∀ k : B, ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆
            pieceDomain Gamma F z) ∧
          ((lo k = 0 ∧ hi k = R k + 1 ∧ ∀ p : Plane, R k < p.1 → v k p = f k p) ∨
            (lo k = -(R k + 1) ∧ hi k = 0 ∧ ∀ p : Plane, p.1 < -R k → v k p = f k p)) ∧
          WeakGradientOn (openCylinder (lo k) (hi k)) (v k) (dx k) (dy k) ∧
          cylinderPeriodic (v k) ∧ MemLp (v k) 2 (modeCellMeasure (lo k) (hi k)) ∧
          Integrable (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k))
            (modeCellMeasure (lo k) (hi k)) ∧
          (∀ p : Plane, p.1 ∈ Icc (lo k) (hi k) →
            U (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base
              ((e k).symm p)) = v k p)) ∧
        (∀ p, (∀ k : B, actualTrimmedPieceInclusion Gamma F z b p ∉
            projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base ''
              ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)))) →
          U (actualTrimmedPieceInclusion Gamma F z b p) = u p) ∧
        ((∑' k : B, ∫ p, cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p
          ∂modeCellMeasure (lo k) (hi k)) ≤
            3 * (domainGradientEnergy (pieceGroup Gamma F z)
              (actualTrimmedPieceDomain Gamma F z b) gx gy).toReal) ∧
        actualPairedOuterBandBudget Gamma F hs hd z hz b gx gy lo hi dx dy := by
  classical
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let B := ConnectedComponents (boundary K C)
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let base : C := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
  obtain ⟨lo, hi, v, dx, dy, hspec, hsum, hPair⟩ :=
    actual_all_native_trial_energy Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  have hwidth (k : B) (r : ℝ) (hr : r ∈ Icc (lo k) (hi k)) :
      |r| < Real.arsinh (1 / Real.sinh (ell k / 2)) := by
    have hell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
    have hbk := hb (lift k).val.1.val (lift k).val.1.property
    have hR : 0 < R k := physicalTrimmingRadius_pos _ b hell hbk
    have hwid := physical_trimming_outer_unit_lt_standard _ b hell hbk hsmall
    have hle : |r| ≤ R k + 1 := by
      rcases (hspec k).2.1 with ⟨hlo, hhi, _hsame⟩ | ⟨hlo, hhi, _hsame⟩
      · rw [hlo, hhi] at hr
        exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
      · rw [hlo, hhi] at hr
        exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact hle.trans_lt hwid
  let S (k : B) := projection K C base '' ((e k).symm ''
    (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)))
  have hex (k : B) := actual_child_band_L2_function Gamma F hs hd z hz
    (lift k).val.1.val (lift k).val.1.property (lift k).val.2 (lift k).property
    C base (lo k) (hi k) (hspec k).1 (pieceDomain_invariant Gamma F z)
    (pieceDomain_closed Gamma F z) (hwidth k) (v k) (hspec k).2.2.2.1
    (physical_finite_closed_cell_memLp (ell k) (lo k) (hi k)
      (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k) (v k) (hspec k).2.2.2.2.1)
  choose uBand hBand hBandLp using hex
  have hS (k : B) : MeasurableSet (S k) :=
    (actual_caller_full_band_isCompact Gamma F hs hd z hz
      (lift k).val.1.val (lift k).val.1.property (lift k).val.2 (lift k).property
      base (lo k) (hi k) (hspec k).1).isClosed.measurableSet
  have hdisj : Pairwise (fun k l : B => Disjoint (S k) (S l)) := by
    intro k l hkl
    apply disjoint_left.mpr
    rintro q ⟨_, ⟨p, hp, rfl⟩, hpq⟩ ⟨_, ⟨r, hr, rfl⟩, hrq⟩
    have hpv : OrbitSurface.projection K ((e k).symm p) = q.val := by
      rw [← projection_val_of_mem K C base _ ((hspec k).1 ⟨p, hp, rfl⟩)]
      exact congrArg Subtype.val hpq
    have hrv : OrbitSurface.projection K ((e l).symm r) = q.val := by
      rw [← projection_val_of_mem K C base _ ((hspec l).1 ⟨r, hr, rfl⟩)]
      exact congrArg Subtype.val hrq
    apply disjoint_left.mp
      (actual_all_native_standard_collar_images_pairwise Gamma F hs hd z hz hkl)
    · exact ⟨(e k).symm p, ⟨p, hwidth k p.1 hp.1, rfl⟩, hpv⟩
    · exact ⟨(e l).symm r, ⟨r, hwidth l r.1 hr.1, rfl⟩, hrv⟩
  obtain ⟨u0, hu0, hu0Lp, _hzero⟩ := actual_trimmed_L2_function_extension Gamma F z b u hu
  let := finite_cut_boundary_components Gamma F hs hd z hz
  let := Fintype.ofFinite B
  obtain ⟨U, hULp, hU, hout⟩ := finite_disjoint_L2_function_glue
    (canonicalArea K C) S hS hdisj uBand hBandLp u0 hu0Lp
  refine ⟨lo, hi, v, dx, dy, U, hULp, ?_, ?_, hsum, hPair⟩
  · intro k
    refine ⟨(hspec k).1, (hspec k).2.1, (hspec k).2.2.1, (hspec k).2.2.2.1,
      (hspec k).2.2.2.2.1, (hspec k).2.2.2.2.2, ?_⟩
    intro p hp
    exact (hU k _ ⟨(e k).symm p, ⟨p, ⟨hp, mem_univ _⟩, rfl⟩, rfl⟩).trans (hBand k p hp)
  · intro p hp
    exact (hout _ hp).trans (hu0 p)

end WP.V5.Stage1.FermiCollar
