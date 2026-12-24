import Papers.WP.Proof.Spectral.Cusps.ShortPantsOddCutoff
import Papers.WP.Proof.Geometry.ActualFiniteCutDoubleEuler
import Papers.WP.Proof.Geometry.ActualEvenWallSwap

/-! Transfer the same signed cutoff and swapping isometry onto the
canonical complete boundaryless hyperbolic double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set Metric Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "B" => boundary (pieceGroup Δ F z) (pieceDomain Δ F z)
local notation "P" => (finiteCutEvenIncludePoint Δ hf F hs hd z hz :
  Space (pieceGroup Δ F z) (pieceDomain Δ F z) → OrbitSurface E)

/-- The genuine closed-form trial saturates at distance one on both
sides of the SAME canonical double, with the actual swapping isometry. -/
theorem exists_finiteCutEven_signed_distance_cutoff_at_wall
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (i : BoundaryWall (pieceDomain Δ F z)) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI : Nonempty B := hB.to_subtype
    let σ := wallEvenSwap Γ C z ho hi hc hconv hgeo i
    ∃ f : OrbitSurface E → ℝ,
      Involutive σ ∧ LipschitzWith 1 f ∧ (∀ x, f (σ x) = -f x) ∧
      (∀ p, f (P p) = min 1 (infDist p B)) ∧
      (∀ x, |f x| = min 1 (infDist x (P '' B))) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let : Nonempty B := hB.to_subtype
  let L := finiteCutDoubleLeft Δ F z hB
  let R := finiteCutDoubleRight Δ F z hB
  let S := finiteCutDoubleSwap Δ F z hB
  obtain ⟨g, hg, hgL, hgR, hgS, _⟩ := exists_finiteCut_signed_distance_cutoff Δ F z hB
  let e₀ : finiteCutMetricDouble Δ F z hB ≃ᵢ OrbitSurface E :=
    wallDoubleEquiv Γ C z ho hi hc hconv hgeo i
  have heL (p : Space Γ C) : e₀ (L p) = P p :=
    (wallDoubleMap_sides Γ C z ho hi hc hconv hgeo i).1 p
  let p₀ : Space (pieceGroup Δ F z) (pieceDomain Δ F z) → OrbitSurface E := P
  have heP (p) : e₀ (L p) = p₀ p := heL p
  let f := g ∘ e₀.symm
  have hS : Involutive S := WP.Geometry.MetricDouble.swapMap_involutive B
  obtain ⟨hL, hR⟩ := finiteCut_double_isometries Δ F z hB
  have hSeamL : p₀ '' B = (e₀ ∘ L) '' B :=
    (funext heP : e₀ ∘ L = p₀) ▸ rfl
  have hSeamR : p₀ '' B = (e₀ ∘ R) '' B := by
    have hLR : L '' B = R '' B := (WP.Geometry.MetricDouble.whole_intersection B
      (finiteCut_physicalBoundary_closed Δ F z)).2
    apply hSeamL.trans
    change (fun p => e₀ (L p)) '' B = (fun p => e₀ (R p)) '' B
    simpa only [image_image] using congrArg (fun A => e₀ '' A) hLR
  have hCover : range L ∪ range R = univ := WP.Geometry.MetricDouble.whole_cover B
  have hOnL (p) : f (e₀ (L p)) = min 1 (infDist p B) := by
    change g (e₀.symm (e₀ (L p))) = _
    rw [e₀.symm_apply_apply, hgL]
  have hOnR (p) : f (e₀ (R p)) = -min 1 (infDist p B) := by
    change g (e₀.symm (e₀ (R p))) = _
    rw [e₀.symm_apply_apply, hgR]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change e₀ (S (e₀.symm (e₀ (S (e₀.symm x))))) = x
    rw [e₀.symm_apply_apply, hS, e₀.apply_symm_apply]
  · simpa only [one_mul] using hg.comp e₀.symm.isometry.lipschitzWith
  · intro x
    change g (e₀.symm (e₀ (S (e₀.symm x)))) = -g (e₀.symm x)
    rw [e₀.symm_apply_apply, hgS]
  · intro p
    change f (p₀ p) = _
    rw [← heP p]
    exact hOnL p
  · intro x
    change |f x| = min 1 (infDist x (p₀ '' B))
    obtain ⟨q, rfl⟩ := e₀.surjective x
    have hq : q ∈ range L ∪ range R := by rw [hCover]; trivial
    rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hOnL, abs_of_nonneg (le_min zero_le_one infDist_nonneg), hSeamL]
      exact congrArg (min 1) (Metric.infDist_image (e₀.isometry.comp hL)).symm
    · rw [hOnR, abs_neg, abs_of_nonneg (le_min zero_le_one infDist_nonneg), hSeamR]
      exact congrArg (min 1) (Metric.infDist_image (e₀.isometry.comp hR)).symm

/-- The original canonical signed cutoff has a literal wall reflection. -/
theorem exists_finiteCutEven_signed_distance_cutoff
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    ∃ (σ : OrbitSurface E ≃ᵢ OrbitSurface E) (f : OrbitSurface E → ℝ),
      Involutive σ ∧ LipschitzWith 1 f ∧ (∀ x, f (σ x) = -f x) ∧
      (∀ p, f (P p) = min 1 (infDist p B)) ∧
      (∀ x, |f x| = min 1 (infDist x (P '' B))) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let : Nonempty B := hB.to_subtype
  obtain ⟨i⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
  obtain ⟨f,hInv,hLip,hOdd,hL,hAbs⟩ :=
    exists_finiteCutEven_signed_distance_cutoff_at_wall Δ hf F hs hd z hz hB i
  exact ⟨wallEvenSwap Γ C z ho hi hc hconv hgeo i,f,hInv,hLip,hOdd,hL,hAbs⟩

end WP.V5.Spectral.ShortPantsResidual
