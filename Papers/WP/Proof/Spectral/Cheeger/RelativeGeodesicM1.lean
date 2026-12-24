import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicM1Reduction
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularCheeger
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicBorderClosing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualWalls
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativeGraph

/-! Assembly of the M.1 estimate on the original finite-cut surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.External.Classical

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "H" => nativeInternalInfimum Δ hf F hs hd z hz

/-- The Neumann Cheeger inequality of Step 1 for the original weak-energy
space, applied to any lower bound on the finite smooth relative cuts. -/
def FiniteCutSmoothRelativeNeumannCheeger : Prop :=
  ∀ h : ℝ≥0∞, h ≠ ⊤ →
    (∀ D : Set (Space Γ C), SmoothRelativeCut Γ C D →
      h * ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D) →
    originalNeumannVarianceGap Γ C (pieceDomain_interior_nonempty Δ F z hz) (h ^ (2 : ℕ) / 4).toReal

/-- The geometric comparison of M.1 and its quantitative gap consequence
from the relative Neumann inequality on the same cut. -/
theorem finiteCut_m1_of_geometry_of_relative_neumann_cheeger
    (hNeumann : FiniteCutSmoothRelativeNeumannCheeger Δ F z hz)
    (hclose : ∀ δ, RelativeCutClosingTarget Δ hf F hs hd z hz δ)
    (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    (hgraph : NativeGeodesicGraphTarget Δ hf F hs hd z hz) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz := by
  intro δ hδ hshort
  refine ⟨m1_geometric_comparison_of_geometry Δ hf F hs hd z hz hδ hshort
    (hclose δ) hstraight hgraph, ?_⟩
  intro hsmall u hu hH
  let a := cutClosingLengthFactor δ
  let h := relativeBound (ENNReal.ofReal a) H
  have hh : h ≠ ⊤ := by
    unfold h relativeBound
    rw [ENNReal.inv_ne_top]
    have ht : (2 : ℝ≥0∞) ≤ ENNReal.ofReal a / H + (ENNReal.ofReal a + 2) :=
      (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_left bot_le)
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) ht).ne'
  have hgap := hNeumann h hh
    (fun D hD => relative_bound_mul_smallerSideArea_le_of_geometry Δ hf F hs hd z hz
      hδ hshort (hclose δ) hstraight hgraph hD)
  obtain ⟨ha, ha₂⟩ := collar_factor_small hδ hsmall
  change 0 < a at ha
  change a ≤ 2 at ha₂
  have hmono : relativeBound (ENNReal.ofReal a) (ENNReal.ofReal u) ≤ h :=
    ENNReal.inv_le_inv.mpr (add_le_add (ENNReal.div_le_div_left hH _) le_rfl)
  have hcoef : u / (a + (a + 2) * u) ≤ h.toReal := by
    have hbound := ENNReal.toReal_mono hh hmono
    have hden : 0 ≤ a + (a + 2) * u :=
      add_nonneg ha.le (mul_nonneg (by linarith) hu.1.le)
    rw [relativeBound_ofReal ha hu.1.le,
      ENNReal.toReal_ofReal (div_nonneg hu.1.le hden)] at hbound
    exact hbound
  have hsmallGap : u ^ 2 / 144 ≤ (h ^ (2 : ℕ) / 4).toReal := by
    apply gap_lower_bound ha ha₂ hu.1 hu.2 hcoef
    rw [ENNReal.toReal_div, ENNReal.toReal_pow]
    norm_num
  intro f hfL2
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsmallGap) bot_le).trans
    (hgap f hfL2)

/-- The proof from the three geometric obligations of M.1. The
coarea estimate is applied to the same finite smooth relative cuts that
the geometric estimate treats, on the same original weak-energy space. -/
theorem finiteCut_m1_of_geometry
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hclose : ∀ δ, RelativeCutClosingTarget Δ hf F hs hd z hz δ)
    (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    (hgraph : NativeGeodesicGraphTarget Δ hf F hs hd z hz) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_geometry_of_relative_neumann_cheeger Δ hf F hs hd z hz
    (fun h hh hcut => finiteCut_neumann_cheeger_of_smooth_relative_cuts
      Δ hf F hs hd z hz (h := h) hsard hlevels hh hcut)
    hclose hstraight hgraph

/-- The local geometric constructions and classical trace inputs needed
by the verified closing, straightening, and Neumann reductions. -/
theorem finiteCut_m1_of_geometric_execution
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hTube : NeatProperArcTube Γ C)
    (hRound : ∀ (δ ε : ℝ) (E : Set (Space Γ C)), 0 < ε → SmoothRelativeCut Γ C E →
      ∃ R : ℝ, 0 < R ∧ ∀ Q : CollarClosingGeometry Δ F hs hd z hz E δ ε,
        RegularClosingStrips Δ F hs hd z hz Q R →
        Nonempty (InteriorCornerRoundingGeometry Γ C
          (assignedRelativeSide E Q.strip Q.fill Q.empty) ε))
    (hplace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (htransport : SignedCutTransport Γ C)
    (harclength : StraighteningArclength Γ C) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_geometry Δ hf F hs hd z hz hsard hlevels
    (fun δ => relativeCutClosingTarget_of_geometric_execution Δ F hs hd z hz hf δ
      (finiteCut_closing_execution_of_rounding Δ F hs hd z hz hTube hRound δ))
    (finiteCut_straightening_of_terminal_placement Δ hf F hs hd z hz
      hplace htransport harclength)
    (finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz)

end WP.Spectral.RelativeGeodesic
