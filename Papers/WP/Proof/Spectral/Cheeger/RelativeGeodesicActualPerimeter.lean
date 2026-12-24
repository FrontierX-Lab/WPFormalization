import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAlignedFermi
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeterFermi

/-! The interior Hausdorff length of an actual regular relative level
is bounded by the same relaxed perimeter used in relative coarea. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar ClassicalTargets
open WP.Analysis.RelaxedCheeger

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "μ" => canonicalArea Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "I" => (Subtype.val ⁻¹' componentOrbitImage Δ F z : Set X)

/-- The coarea test lift in the original upper-plane complex chart. -/
def finiteCutComplexRealLevelLift (u : X → ℝ) (w : ℂ) : ℝ :=
  (domainPlaneLift Γ C hI (fun x => (u x : ℂ)) (w.re, w.im)).re

/-- For the actual finite-cut surface, the interior frontier of a genuinely
regular level contributes its full Hausdorff length to the coarea perimeter.
The original domain lift, area and interior are used throughout. -/
theorem finiteCut_regular_level_interior_length_le_relaxed_perimeter
    (u : X → ℝ) (hu : Continuous u) (r : ℝ)
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C))
    (hregular : ∀ w : ℍ, w ∈ interior C →
      finiteCutComplexRealLevelLift Δ F z hz u w = r →
        fderiv ℝ (finiteCutComplexRealLevelLift Δ F z hz u) (w : ℂ) ≠ 0) :
    let D : Set X := {x | r < u x}
    ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤,
      (Measure.hausdorffMeasure 1 : Measure X) (frontier D ∩ I) ≤ perimeter μ D hD hfin := by
  let D : Set X := {x | r < u x}
  let S : Set X := frontier D ∩ I
  let base := basePoint C hI
  let f := finiteCutComplexRealLevelLift Δ F z hz u
  have hval (w : ℍ) : f w = u (projection Γ C base w) := by
    change (domainPlaneLift Γ C hI (fun x => (u x : ℂ)) (w.re, w.im)).re = _
    rw [domainPlaneLift_coords]
    rfl
  have hOpen : IsOpen D := isOpen_lt continuous_const hu
  have hInt : IsOpen I := ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (cutComponent_open Δ F z)).preimage continuous_subtype_val
  have hlevel : S ⊆ {x | u x = r} := by
    intro x hx
    have hsub : D ⊆ {y | r ≤ u y} := fun _ hy => le_of_lt (show r < u _ from hy)
    have hlo : r ≤ u x := closure_minimal hsub
      (isClosed_le continuous_const hu) hx.1.1
    have hhi : u x ≤ r := le_of_not_gt (fun h => hx.1.2 (hOpen.interior_eq.symm ▸ h))
    exact le_antisymm hhi hlo
  change ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤,
    (Measure.hausdorffMeasure 1 : Measure X) S ≤ perimeter μ D hD hfin
  intro hD hfin
  apply aligned_regular_level_hausdorff_length_le_perimeter Γ C
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) base u r hD hfin
    (isClosed_frontier.measurableSet.inter hInt.measurableSet) hlevel
  intro x hx
  obtain ⟨w, hw, hproj⟩ := hx.2
  have hwInterior := component_subset_interior_domain Δ F z hw
  have hwProj : x = projection Γ C base w :=
    (Subtype.ext ((projection_val_of_mem Γ C base w (interior_subset hwInterior)).trans
      hproj)).symm
  have hwplane : (w.re, w.im) ∈ planeInterior C := by
    refine ⟨w.im_pos, ?_⟩
    rwa [show (⟨⟨w.re, w.im⟩, w.im_pos⟩ : ℍ) = w from UpperHalfPlane.ext (Complex.eta _)]
  have hfsmooth : ContDiffAt ℝ 1 f (w : ℂ) := by
    let g := domainPlaneLift Γ C hI (fun x => (u x : ℂ))
    let E : ℂ → ℝ × ℝ := Complex.equivRealProdCLM
    have hlocal : ContDiffAt ℝ 1 g (E (w : ℂ)) :=
      hsmooth.contDiffAt ((planeInterior_isOpen C).mem_nhds hwplane)
    have hcomp : ContDiffAt ℝ 1 (g ∘ E) (w : ℂ) :=
      hlocal.comp (w : ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
    change ContDiffAt ℝ 1 (Complex.reCLM ∘ (g ∘ E)) (w : ℂ)
    exact Complex.reCLM.contDiff.contDiffAt.comp (w : ℂ) hcomp
  have hfregular : fderiv ℝ f (w : ℂ) ≠ 0 :=
    hregular w hwInterior (show f w = r by rw [hval, ← hwProj]; exact hlevel hx)
  obtain ⟨A, hA, hAreg⟩ := exists_tangent_aligned_fermi_frame w hfsmooth hfregular
  have hzero : fermiPoint 0 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [fermiPoint]
  have hfun : (fun p : ℝ × ℝ => f (A • fermiPoint p.1 p.2 : ℍ)) =
      fun p : ℝ × ℝ => u (projection Γ C base (A • fermiPoint p.1 p.2)) :=
    funext fun p => hval _
  refine ⟨A, by rwa [hzero, hA], by rwa [hzero, hA], ?_⟩
  simpa only [hfun] using hAreg

end WP.Spectral.RelativeGeodesic
