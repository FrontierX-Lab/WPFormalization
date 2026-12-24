import Papers.WP.Proof.Geometry.ActualNativeTrialFamily.ActualSelectedLocalTrial
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeOuterEnergySum

/-! All physical boundary components receive simultaneous genuine local
weak-H1 extensions. Their TOTAL energy is at most THREE times the SAME
trimmed-domain energy, without a physical-boundary cardinality factor. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

/-- The physical density integrated over a single actual period strip. -/
def weakCollarBandEnergy (ell lo hi : ℝ) (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p) ∂modeCellMeasure lo hi

/-- Paired energy of the constructed bands and their own original outer
strips. The same collar frame, energy and original trimmed set are kept. -/
def actualPairedOuterBandBudget (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ) (gx gy : Plane → ℂ) :
    let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
    (B → ℝ) → (B → ℝ) → (B → Plane → ℂ) → (B → Plane → ℂ) → Prop :=
  fun lo hi dx dy =>
    let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let e := fun k => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let A := fun k => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let Gx := fun k => framedFermiWeakGradientX (A k) (ell k) gx gy
    let Gy := fun k => framedFermiWeakGradientY (A k) (ell k) gx gy
    ∃ loO hiO : B → ℝ,
      (∀ k, Ioo (loO k) (hiO k) ⊆ Ioo (lo k) (hi k)) ∧
      (∀ k, (e k).symm '' (Ioo (loO k) (hiO k) ×ˢ (univ : Set ℝ)) ⊆
        interior (actualTrimmedPieceDomain Gamma F z b)) ∧
      (∑' k, weakCollarBandEnergy (ell k) (lo k) (hi k) (dx k) (dy k)) ≤
        3 * (∑' k, weakCollarBandEnergy (ell k) (loO k) (hiO k) (Gx k) (Gy k)) ∧
      (∑' k, weakCollarBandEnergy (ell k) (loO k) (hiO k) (Gx k) (Gy k)) ≤
        domainGradientEnergy (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) gx gy

theorem actual_all_native_trial_energy (Gamma : Subgroup SL(2, ℝ))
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
    ∃ lo hi : B → ℝ, ∃ v dx dy : B → Plane → ℂ,
      (∀ k : B, ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆
          pieceDomain Gamma F z) ∧
        ((lo k = 0 ∧ hi k = R k + 1 ∧ ∀ p : Plane, R k < p.1 → v k p = f k p) ∨
          (lo k = -(R k + 1) ∧ hi k = 0 ∧ ∀ p : Plane, p.1 < -R k → v k p = f k p)) ∧
        WeakGradientOn (openCylinder (lo k) (hi k)) (v k) (dx k) (dy k) ∧
        cylinderPeriodic (v k) ∧ MemLp (v k) 2 (modeCellMeasure (lo k) (hi k)) ∧
        Integrable (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k))
          (modeCellMeasure (lo k) (hi k))) ∧
      ((∑' k : B, ∫ p, cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p
        ∂modeCellMeasure (lo k) (hi k)) ≤
          3 * (domainGradientEnergy (pieceGroup Gamma F z)
            (actualTrimmedPieceDomain Gamma F z b) gx gy).toReal) ∧
      actualPairedOuterBandBudget Gamma F hs hd z hz b gx gy lo hi dx dy := by
  classical
  let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let Gx := fun k : B => framedFermiWeakGradientX (A k) (ell k) gx gy
  let Gy := fun k : B => framedFermiWeakGradientY (A k) (ell k) gx gy
  let E := domainGradientEnergy (pieceGroup Gamma F z)
    (actualTrimmedPieceDomain Gamma F z b) gx gy
  obtain ⟨loO, hiO, hO, hsum⟩ := actual_all_native_outer_energy_sum
    Gamma F hs hd z hz b hb hsmall u gx gy hw
  have hex (k : B) := actual_selected_local_weak_H1_extension Gamma F hs hd z hz k b hb hsmall
    (loO k) (hiO k) (hO k).1 (hO k).2 u hu gx gy hw hE
  choose lo hi v dx dy hfull hside hweak hper hL2 hInt hRaw hEnergy hAligned using hex
  let := finite_cut_boundary_components Gamma F hs hd z hz
  let := Fintype.ofFinite B
  let eO := fun k : B => ∫⁻ p, ENNReal.ofReal
    (cylinderWeakPhysicalDensity (ell k) (Gx k) (Gy k) p) ∂modeCellMeasure (loO k) (hiO k)
  have hsumO : (∑ k : B, eO k) ≤ E := by
    simpa only [tsum_fintype] using hsum
  have hfinite (k : B) : eO k ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt
      ((Finset.single_le_sum (fun i _ => (bot_le : 0 ≤ eO i)) (Finset.mem_univ k)).trans hsumO) hE
  have hreal (k : B) :
      (∫ p, cylinderWeakPhysicalDensity (ell k) (Gx k) (Gy k) p
        ∂modeCellMeasure (loO k) (hiO k)) = (eO k).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg (ell k)
        (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k) (Gx k) (Gy k)))
      (hRaw k).aestronglyMeasurable
  have hsumReal : (∑ k : B, (eO k).toReal) ≤ E.toReal := by
    rw [← ENNReal.toReal_sum (fun k _ => hfinite k)]
    exact ENNReal.toReal_mono (ne_of_lt hE) hsumO
  refine ⟨lo, hi, v, dx, dy, fun k => ⟨hfull k, hside k, hweak k, hper k, hL2 k, hInt k⟩, ?_, ?_⟩
  · rw [tsum_fintype]
    calc
      _ ≤ ∑ k : B, 3 * (eO k).toReal := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hEnergy k
        rwa [hreal k] at hk
      _ = 3 * ∑ k : B, (eO k).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * E.toReal := mul_le_mul_of_nonneg_left hsumReal (by norm_num)
  · refine ⟨loO, hiO, hAligned, fun k => (hO k).2, ?_, hsum⟩
    change (∑' k : B, weakCollarBandEnergy (ell k) (lo k) (hi k) (dx k) (dy k)) ≤ 3 * ∑' k, eO k
    rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hnew : weakCollarBandEnergy (ell k) (lo k) (hi k) (dx k) (dy k) =
        ENNReal.ofReal (∫ p, cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p
          ∂modeCellMeasure (lo k) (hi k)) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt k) (Filter.Eventually.of_forall
        (cylinderWeakPhysicalDensity_nonneg (ell k)
          (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k) (dx k) (dy k)))).symm
    rw [hnew]
    have hk := ENNReal.ofReal_le_ofReal (hEnergy k)
    rw [hreal k, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_toReal (hfinite k)] at hk
    simpa using hk

end WP.V5.Stage1.FermiCollar
