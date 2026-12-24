import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRoundedPhysicalFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFrontierGluing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicM1

/-! Appendix M.1 Step 2 on the original finite cut. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.Classical

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- Close the original relative interface with the exact area and length
budgets using the local returning-arc disks, neat arc tubes and compact
regular-level classification. -/
theorem finiteCut_relativeCutClosingTarget_of_returning_disks
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hDisk : FiniteCutReturningArcDisks Δ F hs hd z hz)
    (δ : ℝ) : RelativeCutClosingTarget Δ hf F hs hd z hz δ := by
  letI : IsFiniteMeasure (canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
    ⟨lt_of_le_of_lt (canonicalArea_le_ambient Δ F z hz) (lt_top_iff_ne_top.mpr hf)⟩
  apply relativeCutClosingTarget_of_geometric_execution Δ F hs hd z hz hf δ
  refine finiteCut_closing_execution_of_rounding_of_returning_disks Δ F hs hd z hz hTube hDisk ?_ δ
  intro d ε E hε hE
  refine ⟨1, zero_lt_one, ?_⟩
  intro Q hQ
  obtain ⟨A, extra, changed, hOpen, hReg, hCompact, hInt, hLocal, hFront, hDiff, hLen, hArea⟩ :=
    finiteCut_round_assigned_side_local_physical_equations Δ F hs hd z hz Q hE hQ hε
  have hSmooth := finiteCut_smoothInternalCut_of_local_smooth_frontier Δ hf F hs hd z hz
    hLevels hOpen hReg hCompact hInt (hasLocalSmoothFrontier_of_physical_signed_neighborhoods hLocal)
  exact ⟨⟨A, hSmooth, extra, changed, hFront, hDiff, hLen, hArea⟩⟩

/-- Close the original relative interface using the proved returning-arc disk
theorem, classical neat arc tubes and compact regular-level classification. -/
theorem finiteCut_relativeCutClosingTarget_of_classical_inputs
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (δ : ℝ) : RelativeCutClosingTarget Δ hf F hs hd z hz δ :=
  finiteCut_relativeCutClosingTarget_of_returning_disks Δ hf F hs hd z hz hTube hLevels
    (finiteCut_nonexiting_arc_relative_disk Δ F z hz hs hd) δ

/-- Equation (M.1) assuming the local returning-arc disk construction,
terminal placement and the classical geometric inputs. -/
theorem finiteCut_m1_comparison_of_terminal_isotopy_of_returning_disks
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hDisk : FiniteCutReturningArcDisks Δ F hs hd z hz)
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hArclength : StraighteningArclength (pieceGroup Δ F z) (pieceDomain Δ F z))
    {δ : ℝ} (hδ : 0 < δ) (hShort : NativeBoundaryShort Δ F hs hd z hz δ) :
    relativeBound (ENNReal.ofReal (cutClosingLengthFactor δ))
        (nativeInternalInfimum Δ hf F hs hd z hz) ≤
      smoothRelativeCheeger (pieceGroup Δ F z) (pieceDomain Δ F z) :=
  m1_geometric_comparison_of_geometry Δ hf F hs hd z hz hδ hShort
    (finiteCut_relativeCutClosingTarget_of_returning_disks Δ hf F hs hd z hz hTube hLevels hDisk δ)
    (finiteCut_straightening_of_terminal_placement Δ hf F hs hd z hz hPlace hTransport hArclength)
    (finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz)

/-- Equation (M.1) on the actual finite cut, under the paper-internal
terminal placement condition and the stated classical geometric inputs.
The comparison uses the source infima, including the empty internal infimum. -/
theorem finiteCut_m1_comparison_of_terminal_isotopy
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hArclength : StraighteningArclength (pieceGroup Δ F z) (pieceDomain Δ F z))
    {δ : ℝ} (hδ : 0 < δ) (hShort : NativeBoundaryShort Δ F hs hd z hz δ) :
    relativeBound (ENNReal.ofReal (cutClosingLengthFactor δ))
        (nativeInternalInfimum Δ hf F hs hd z hz) ≤
      smoothRelativeCheeger (pieceGroup Δ F z) (pieceDomain Δ F z) :=
  finiteCut_m1_comparison_of_terminal_isotopy_of_returning_disks Δ hf F hs hd z hz hTube hLevels
    (finiteCut_nonexiting_arc_relative_disk Δ F z hz hs hd) hPlace hTransport hArclength hδ hShort

/-- Lemma M.1 under the relative Neumann inequality and returning-arc disk
construction, together with terminal placement and classical geometric inputs. -/
theorem finiteCut_m1_of_terminal_isotopy_of_returning_disks_and_neumann_cheeger
    (hNeumann : FiniteCutSmoothRelativeNeumannCheeger Δ F z hz)
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hDisk : FiniteCutReturningArcDisks Δ F hs hd z hz)
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hArclength : StraighteningArclength (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_geometry_of_relative_neumann_cheeger Δ hf F hs hd z hz hNeumann
    (finiteCut_relativeCutClosingTarget_of_returning_disks Δ hf F hs hd z hz hTube hLevels hDisk)
    (finiteCut_straightening_of_terminal_placement Δ hf F hs hd z hz hPlace hTransport hArclength)
    (finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz)

/-- The same cut now supplies its own closing construction. The
remaining geometric input is the terminal isotopy of the original
finite family, together with classical trace transport and arclength. -/
theorem finiteCut_m1_of_terminal_isotopy
    (hsard : ScalarPlanarSard)
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hArclength : StraighteningArclength (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_geometry Δ hf F hs hd z hz hsard hLevels
    (finiteCut_relativeCutClosingTarget_of_classical_inputs Δ hf F hs hd z hz hTube hLevels)
    (finiteCut_straightening_of_terminal_placement Δ hf F hs hd z hz hPlace hTransport hArclength)
    (finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz)

end WP.Spectral.RelativeGeodesic
