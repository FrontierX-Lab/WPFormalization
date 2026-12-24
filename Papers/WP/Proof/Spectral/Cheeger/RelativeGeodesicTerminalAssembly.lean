import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalWallCarrier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalNeighborhoods
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Use the selected native walls and remnant topology in the original
componentwise terminal-placement construction. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

/-- These are the original local terminal-color neighborhoods for the
selected primitive wall union. The ignored set is on the physical cuffs
or among finitely many disk centers of the same cut. -/
theorem finiteCut_terminal_off_selected_walls
    (S : Finset (Classes.Primitive Γ))
    (ignored points : Set X) (hPoints : points.Finite)
    (hIgnored : ignored ⊆ boundary Γ C ∪ points) :
    ∀ x ∉ (⋃ c ∈ S, wall c), ∃ U, IsOpen U ∧ x ∈ U ∧
      Disjoint U (⋃ c ∈ S, wall c) ∧ IsPreconnected (U \ ignored) :=
  finiteCut_terminal_off_wall_neighborhoods Δ F hs hd z hz
    (⋃ c ∈ S, wall c) ignored points
    (finiteCut_terminal_wallCarrier_closed Δ hf F hs hd z hz S) hPoints hIgnored

/-- Supply limit nullity, remnant density, and off-wall connected
neighborhoods to the original placement consumer. -/
def finiteCut_terminalPlacement_of_selected_walls
    {n : ℕ} {ι : Type*} [Fintype ι]
    (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (S : Finset (Classes.Primitive Γ)) (ignored points : Set (Space Γ C))
    (hPoints : points.Finite) (hIgnored : ignored ⊆ boundary Γ C ∪ points)
    (hInterior : ∀ c ∈ S, ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (hOldFrontier : frontier D = ⋃ i, (f i).trace)
    (A : CompactCutIsotopy Γ C) (localMotion : ℕ → ι → CompactCutIsotopy Γ C)
    (region : ι → ℕ → Set (OrbitSurface Γ)) (component : Fin n → ι)
    (hClosed : ∀ j k, IsClosed (region j k)) (hAnti : ∀ j, Antitone (region j))
    (hDisj : ∀ k, (univ : Set ι).PairwiseDisjoint (fun j => region j k))
    (hFixed : ∀ k j t x, x ∉ region j k → (localMotion k j).map t x = x)
    (hLimit : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set (Space Γ C)) = (⋃ c ∈ S, wall c) ∪ ignored)
    (hIgnoredClosed : IsClosed ignored)
    (trace : Fin n → StraighteningTrace) (frame : Fin n → SL(2, ℝ)) (deck : Fin n → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
        frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement))
    (hInitial : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val)
    (terminal : ℕ → Fin n → LiftedCurve)
    (hModel : ∀ k i, (trace i).IsTerminalCurve k (terminal k i))
    (hInitialMotion : ∀ i (t : unitInterval),
      A.coverLift (1, frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal 0 i) t.val)
    (hLocal : ∀ k i (t : unitInterval),
      (localMotion k (component i)).coverLift
          (1, frame i • (trace i).curvePoint (terminal k i) t.val) =
        frame i • (trace i).curvePoint (terminal (k + 1) i) t.val)
    (hIn : ∀ k i (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).curvePoint (terminal k i) t.val) ∈
        region (component i) k) :
    CutTerminalPlacement D f (⋃ c ∈ S, wall c) := by
  have hNull : canonicalArea Γ C ((⋃ c ∈ S, wall c) ∪ ignored) = 0 :=
    measure_union_null (finiteCut_terminal_wallCarrier_null Δ hf F hs hd z hz S hInterior)
      (finiteCut_terminal_remnants_null Δ F z hz ignored points hPoints hIgnored)
  have hLimitNull : canonicalArea Γ C (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k) = 0 :=
    (congrArg (fun E : Set (Space Γ C) => canonicalArea Γ C E) hLimit).trans hNull
  have hWallNull (j : ι) : canonicalArea Γ C (⋂ k, Subtype.val ⁻¹' region j k) = 0 :=
    measure_mono_null (subset_iUnion (fun j => ⋂ k, Subtype.val ⁻¹' region j k) j) hLimitNull
  exact CutTerminalPlacement.of_componentwise_compression D f (⋃ c ∈ S, wall c) ignored
    hOldFrontier A localMotion region component hClosed hAnti hDisj hFixed hLimit hWallNull
    hIgnoredClosed
    (finiteCut_terminal_remnants_dense_compl Δ F hs hd z hz ignored points hPoints hIgnored)
    (finiteCut_terminal_off_selected_walls Δ hf F hs hd z hz S ignored points hPoints hIgnored)
    trace frame deck hDeck hInitial terminal hModel hInitialMotion hLocal hIn

end WP.Spectral.RelativeGeodesic
