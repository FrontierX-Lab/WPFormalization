import Papers.WP.Proof.Geometry.ActualMetricDoubleFold
import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleRestriction

/-! The even extension of an arbitrary original finite-cut function on the
canonical complete double. The fold uses the same chamber and the same area
as the original Neumann form. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "A" => canonicalArea Γ C
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "E" => wallEvenSL Γ C z ho
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "P" => wallLeftMap Γ C z ho
local notation "fold" => finiteCutEvenRetraction Δ hf F hs hd z hz

/-- The canonical fold sends the whole reflected copy back to its original
points, regardless of the choice of boundary wall indexing that copy. -/
theorem finiteCutEvenRetraction_right (i : BoundaryWall C) (x : Space Γ C) :
    fold (wallRightMap Γ C z ho i x) = x := by
  classical
  have hfront : i.val.Nonempty := by
    obtain ⟨J, hJ⟩ := i.property
    exact hJ.1.symm ▸ range_nonempty (conjugateAxis J)
  obtain ⟨w, hw⟩ := hfront
  have hw' : w ∈ frontier C := i.property.choose_spec.2 hw
  let p : Space Γ C := restrictedProjection Γ C ⟨w, (hc).frontier_subset hw'⟩
  have hp : p ∈ B := by
    change w ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rwa [preimage_frontier Γ C hi]
  have hB : (B).Nonempty := ⟨p, hp⟩
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  let : Nonempty B := hB.to_subtype
  let j := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
  let e := wallDoubleEquiv Γ C z ho hi hc hconv hgeo j
  let R := Metric.toGlueR (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
  have hR : e (R x) = wallRightMap Γ C z ho j x :=
    (wallDoubleMap_sides Γ C z ho hi hc hconv hgeo j).2 x
  simp only [finiteCutEvenRetraction, dite_eq_left hB]
  change WP.Geometry.MetricDouble.fold B (e.symm (wallRightMap Γ C z ho i x)) = x
  rw [wallRightMap_independent Γ C z ho i j, ← hR, e.symm_apply_apply]
  exact (WP.Geometry.MetricDouble.fold_sides B).2 x

open Classical in
/-- The actual double pushes forward to the sum of the two original areas.
In the empty-boundary branch there is one unchanged copy. -/
theorem finiteCutEvenRetraction_map_area :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
    Measure.map fold (OrbitSurface.area E) = if (B).Nonempty then A + A else A := by
  classical
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  have hF : Measurable fold :=
    (finiteCutEvenRetraction_lipschitz Δ hf F hs hd z hz).continuous.measurable
  have hL : Measurable P :=
    (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).continuous.measurable
  have hleft : fold ∘ P = id := funext (finiteCutEvenRetraction_section Δ hf F hs hd z hz)
  by_cases hB : (B).Nonempty
  · haveI : Nonempty B := hB.to_subtype
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    let R := wallRightMap Γ C z ho i
    have hR : Measurable R :=
      (wallOrbitMap_isometry Γ C z ho hi hc hconv hgeo _ _).continuous.measurable
    have hright : fold ∘ R = id := funext (finiteCutEvenRetraction_right Δ hf F hs hd z hz i)
    have hm : (A).map P + (A).map R = OrbitSurface.area E :=
      wallMaps_area_sum Γ C z ho hi hc hconv hgeo i
    rw [← hm, Measure.map_add _ _ hF, Measure.map_map hF hL, Measure.map_map hF hR, hleft,
      hright, Measure.map_id, ite_eq_left hB]
  · have hm : (A).map P = OrbitSurface.area E :=
      wallEmpty_area_map Γ C z ho hi hc hconv hgeo (not_nonempty_iff_eq_empty.mp hB)
    rw [← hm, Measure.map_map hF hL, hleft, Measure.map_id, ite_eq_right hB]

/-- The folded extension of an original square-integrable function is
square-integrable on the same complete double used in the form. -/
theorem finiteCutEvenExtension_memLp :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
    ∀ (u : Space Γ C → ℂ), MemLp u 2 A → MemLp (u ∘ fold) 2 (OrbitSurface.area E) := by
  classical
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  intro u hu
  have hmap := finiteCutEvenRetraction_map_area Δ hf F hs hd z hz
  have hm : MemLp u 2 (Measure.map fold (OrbitSurface.area E)) := by
    rw [hmap]
    split_ifs with hB
    · simpa only [two_smul] using hu.smul_measure (c := 2) (by norm_num)
    · exact hu
  exact hm.comp_of_map
    (finiteCutEvenRetraction_lipschitz Δ hf F hs hd z hz).continuous.measurable.aemeasurable

/-- The original interior weak-test lift agrees pointwise with the extension's
complete lift. In particular this equality concerns the original function. -/
theorem finiteCutEvenExtension_lift_eq
    (u : Space Γ C → ℂ) :
    EqOn (planeLift E (u ∘ fold)) (domainPlaneLift Γ C hI u) (planeInterior C) := by
  have hsection : (u ∘ fold) ∘ finiteCutEvenIncludePoint Δ hf F hs hd z hz = u := by
    funext x
    exact congrArg u (finiteCutEvenRetraction_section Δ hf F hs hd z hz x)
  change EqOn (planeLift (finiteCutEvenGroup Δ F z hz) (u ∘ fold))
    (domainPlaneLift Γ C hI u) (planeInterior C)
  simpa only [hsection] using
    (finiteCutEven_domainPlaneLift_eq Δ hf F hs hd z hz (u ∘ fold)).symm

end WP.Geometry.HyperbolicModel.FiniteCut
