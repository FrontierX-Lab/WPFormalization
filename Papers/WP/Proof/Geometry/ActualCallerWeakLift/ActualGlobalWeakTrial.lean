import Papers.WP.Proof.Geometry.ActualTrimmedTrialOverlap.ActualGlobalTrialWithOverlap
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualNativeWeakPatchCover
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualDomainLocalWeakDeckImage
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.WeakGradientCountableGlue

/-! The ACTUAL global quotient trial has a genuine weak gradient on the
WHOLE original caller interior. Every original local trial, its physical
energy and original trimmed-interior values are retained. The global gradient
is constructed from the true countable deck cover; it is not a desired field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_global_quotient_weak_trial (Gamma : Subgroup SL(2, ℝ))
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
      ∃ Gx Gy : Plane → ℂ,
        WeakGradientOn (planeInterior (pieceDomain Gamma F z))
          (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            (pieceDomain_interior_nonempty Gamma F z hz) U) Gx Gy ∧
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
        EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
          (pieceDomain_interior_nonempty Gamma F z hz) U)
          (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
            (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
          (planeInterior (actualTrimmedPieceDomain Gamma F z b)) ∧
        ((∑' k : B, ∫ p, cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p
          ∂modeCellMeasure (lo k) (hi k)) ≤
            3 * (domainGradientEnergy (pieceGroup Gamma F z)
              (actualTrimmedPieceDomain Gamma F z b) gx gy).toReal) ∧
        actualPairedOuterBandBudget Gamma F hs hd z hz b gx gy lo hi dx dy := by
  classical
  obtain ⟨lo, hi, v, dx, dy, U, hLp, hAll, hout, hEq, hsum, hPair⟩ :=
    actual_global_quotient_L2_trial_with_overlap Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let hI := pieceDomain_interior_nonempty Gamma F z hz
  let B := ConnectedComponents (boundary K C)
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let W (k : B) := framedOpenSet (A k) (physicalFermiStrip (ell k) (lo k) (hi k))
  let fx (k : B) := moebiusWeakGradientX (A k)
    (fermiWeakGradientX (ell k) (dx k) (dy k)) (fermiWeakGradientY (ell k) (dx k) (dy k))
  let fy (k : B) := moebiusWeakGradientY (A k)
    (fermiWeakGradientX (ell k) (dx k) (dy k)) (fermiWeakGradientY (ell k) (dx k) (dy k))
  let V : Option (B × K) → Set Plane
    | none => planeInterior Cb
    | some (k, gamma) => framedOpenSet (gamma : SL(2, ℝ)) (W k)
  let Gx : Option (B × K) → Plane → ℂ
    | none => gx
    | some (k, gamma) => moebiusWeakGradientX (gamma : SL(2, ℝ)) (fx k) (fy k)
  let Gy : Option (B × K) → Plane → ℂ
    | none => gy
    | some (k, gamma) => moebiusWeakGradientY (gamma : SL(2, ℝ)) (fx k) (fy k)
  have hW (k : B) : IsOpen (W k) :=
    isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)
  have hV (i : Option (B × K)) : IsOpen (V i) := by
    cases i with
    | none => exact planeInterior_isOpen Cb
    | some p => exact isOpen_framedOpenSet _ (hW p.1)
  have hweak (i : Option (B × K)) :
      WeakGradientOn (V i) (domainPlaneLift K C hI U) (Gx i) (Gy i) := by
    cases i with
    | none =>
      exact weakGradientOn_congr_function (planeInterior_isOpen Cb).measurableSet hEq.symm hw
    | some p =>
      rcases p with ⟨k, gamma⟩
      have hband := actual_caller_band_weakGradient Gamma F z hz
        (lift k).val.1.val (lift k).val.2
        ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩ (lo k) (hi k) (hAll k).1 U
        (v k) (dx k) (dy k) (hAll k).2.2.1 (hAll k).2.2.2.2.2.2
      exact actual_domain_local_weak_deck_image K C (pieceDomain_invariant Gamma F z)
        hI U (W k) (hW k) inter_subset_left (fx k) (fy k) hband gamma
  have hside (k : B) :
      (lo k = 0 ∧ hi k = physicalTrimmingRadius (ell k) b + 1) ∨
        (lo k = -(physicalTrimmingRadius (ell k) b + 1) ∧ hi k = 0) := by
    rcases (hAll k).2.1 with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _⟩
    · exact Or.inl ⟨hlo, hhi⟩
    · exact Or.inr ⟨hlo, hhi⟩
  have hcover : planeInterior C ⊆ ⋃ i, V i := by
    intro p hp
    obtain ⟨hupper, hx⟩ := hp
    let x : ℍ := ⟨⟨p.1, p.2⟩, hupper⟩
    obtain htrim | ⟨k, gamma, hkg⟩ := actual_native_band_deck_cover Gamma F hs hd z hz b hb hsmall
      lo hi (fun k => (hAll k).1) hside x hx
    · exact mem_iUnion_of_mem none ⟨hupper, htrim⟩
    · exact mem_iUnion_of_mem (some (k, gamma)) hkg
  let := finite_cut_boundary_components Gamma F hs hd z hz
  obtain ⟨gxOld, gyOld, hwhole, _hlocal⟩ :=
    weakGradientOn_countable_open_glue V hV (domainPlaneLift K C hI U) Gx Gy hweak
  exact ⟨lo, hi, v, dx, dy, U, gxOld, gyOld, weakGradientOn_mono hcover hwhole,
    hLp, hAll, hout, hEq, hsum, hPair⟩

end WP.V5.Stage1.FermiCollar
