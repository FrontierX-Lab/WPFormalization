import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalAssembly
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTransportedNullSupports

/-! Combine essential terminal motions with null contractions in source
coordinates and construct the original stabilized-side placement. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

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

include hf hs hd hz in
/-- The original terminal placement after transporting the contracting
null blocks through the moving essential family. Their additional
limiting remnants form a finite set in the same cut. -/
def finiteCut_terminalPlacement_of_transported_null_supports
    {n : ℕ} (D : Set X) (f : Fin n → ClosedLoop X)
    (hFront : frontier D = ⋃ i, (f i).trace)
    (S : Finset (Classes.Primitive Γ))
    (hI : ∀ c ∈ S, ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (ignored : Set X) (hIgnored : ignored ⊆ boundary Γ C) (hIgnoredClosed : IsClosed ignored)
    (base : CompactCutIsotopy Γ C) (E N : ℕ → CompactCutIsotopy Γ C)
    (R disks : ℕ → Set X) (hRAnti : Antitone R) (hDAnti : Antitone disks)
    (hRClosed : ∀ k, IsClosed (R k)) (hDClosed : ∀ k, IsClosed (disks k))
    (hRLimit : (⋂ k, R k) = (⋃ c ∈ S, wall c) ∪ ignored)
    (hCenters : (⋂ k, disks k).Finite)
    (hE : ∀ n k, n ≤ k → ∀ x ∉ R n, ((E k).restrict 1).symm x = ((E n).restrict 1).symm x)
    (hN : ∀ n k, n ≤ k → ∀ x ∉ disks n, ((N k).restrict 1).symm x = ((N n).restrict 1).symm x) :
    let motion (k : ℕ) := (base.followedBy (N k)).followedBy (E k)
    let U (k : ℕ) := R k ∪ (E k).restrict 1 '' disks k
    StraighteningAnnulus f motion →
    (∀ k i, (motion k).restrict 1 '' (f i).trace ⊆ U k) →
    CutTerminalPlacement D f (⋃ c ∈ S, wall c) := by
  dsimp only
  intro annuli hEnds
  let motion (k : ℕ) := (base.followedBy (N k)).followedBy (E k)
  let U (k : ℕ) := R k ∪ (E k).restrict 1 '' disks k
  let walls : Set X := ⋃ c ∈ S, wall c
  obtain ⟨hAnti,hClosed,hExtraExists,hInv⟩ := transported_null_supports_shrink
    (fun k => (E k).restrict 1) (fun k => (N k).restrict 1) R disks
    hRAnti hDAnti hRClosed hDClosed hCenters hE hN
  let extra := Classical.choose hExtraExists
  have hExtra : extra.Finite := (Classical.choose_spec hExtraExists).1
  have hLimit : (⋂ k, U k) = (⋂ k, R k) ∪ extra := (Classical.choose_spec hExtraExists).2
  let remnants := ignored ∪ extra
  have hRem : remnants ⊆ boundary Γ C ∪ extra := union_subset_union hIgnored Subset.rfl
  have hMixedLimit : (⋂ k, U k) = walls ∪ remnants := by
    calc
      _ = (⋂ k, R k) ∪ extra := hLimit
      _ = walls ∪ remnants := by
        rw [hRLimit]
        change (walls ∪ ignored) ∪ extra = walls ∪ (ignored ∪ extra)
        exact union_assoc _ _ _
  have hSide : ∀ n k, n ≤ k → ∀ x ∉ U n,
      x ∈ (motion k).imageSide D ↔ x ∈ (motion n).imageSide D := by
    intro n k hnk x hx
    have he := hInv n k hnk x hx
    rw [show (motion k).imageSide D = (E k).imageSide ((N k).imageSide (base.imageSide D)) by
        dsimp only [motion]
        rw [CompactCutIsotopy.followedBy_imageSide,CompactCutIsotopy.followedBy_imageSide],
      show (motion n).imageSide D = (E n).imageSide ((N n).imageSide (base.imageSide D)) by
        dsimp only [motion]
        rw [CompactCutIsotopy.followedBy_imageSide,CompactCutIsotopy.followedBy_imageSide]]
    simp only [CompactCutIsotopy.imageSide_eq,Homeomorph.image_eq_preimage_symm,mem_preimage]
    rw [he]
  exact CutTerminalPlacement.of_stable_motion D f walls remnants hFront motion annuli U
    hAnti hClosed hMixedLimit
    (measure_union_null (finiteCut_terminal_wallCarrier_null Δ hf F hs hd z hz S hI)
      (finiteCut_terminal_remnants_null Δ F z hz remnants extra hExtra hRem))
    (hIgnoredClosed.union hExtra.isClosed)
    (finiteCut_terminal_remnants_dense_compl Δ F hs hd z hz remnants extra hExtra hRem)
    (finiteCut_terminal_off_selected_walls Δ hf F hs hd z hz S remnants extra hExtra hRem)
    hSide hEnds

end WP.Spectral.RelativeGeodesic
