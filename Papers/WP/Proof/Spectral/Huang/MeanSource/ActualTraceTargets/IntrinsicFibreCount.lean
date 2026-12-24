import Papers.WP.Proof.Local.BorderedSource.CanonicalCoreCoordinates
import Papers.WP.Proof.Local.BorderedSource.SameCorePrimitiveEquivalence
import Papers.WP.Proof.Critical.PrimitiveCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u₁ v₁ u₂ v₂
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
open Set MeasureTheory

namespace WP.V5.Spectral.ActualTraceReview
open WP WP.External WP.External.HyperbolicPacking WP.Critical.PrimitivePacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Stage1
open WP.Geometry.HyperbolicModel ConvexDomain

theorem sameMarked_short_card_eq {Γ : SurfaceGroup} {N : BorderedGeometry.{u₁,v₁}}
    {M : BorderedGeometry.{u₂,v₂}} (N₀ : CoreCoordinateRealization N.surface Γ)
    (M₀ : CoreCoordinateRealization M.surface Γ) (T : ℝ) :
    (N.curves.short T).card = (M.curves.short T).card := by
  let e := sameMarkedCorePrimitiveEquiv (B := N) (D := M) N₀ M₀
  have hMap : (N.curves.short T).map e.toEmbedding = M.curves.short T := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Finset.mem_map_equiv, e.symm_apply_apply]
    rw [N.curves.mem_short, M.curves.mem_short]
    change N.curves.length y ≤ T ↔ M.curves.length (e y) ≤ T
    rw [(sameMarkedCorePrimitiveEquiv_length_trace N₀ M₀ y).1]
  rw [← hMap, Finset.card_map]

theorem sameMarked_negativeEuler_eq {Γ : SurfaceGroup} {N : BorderedGeometry.{u₁,v₁}}
    {M : BorderedGeometry.{u₂,v₂}} (N₀ : CoreCoordinateRealization N.surface Γ)
    (M₀ : CoreCoordinateRealization M.surface Γ) :
    (N.negativeEuler : ℝ) = (M.negativeEuler : ℝ) := by
  have hn := N₀.area_preserving.measure_preimage MeasurableSet.univ.nullMeasurableSet
  have hm := M₀.area_preserving.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at hn hm
  have he := congrArg ENNReal.toReal (hn.symm.trans hm)
  rw [N.gauss_bonnet, M.gauss_bonnet, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at he
  apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) he

/-- The original native catalogue has the same periods as the actual even
double's intrinsic half. The upper bound uses that original native area. -/
theorem native_short_card_bound {Γ : SurfaceGroup} {N : BorderedGeometry.{u₁,v₁}}
    (N₀ : CoreCoordinateRealization N.surface Γ)
    (l : SL2Lift (Deck Γ)) (T : ℝ) :
    letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := CoherentLift.lift_discrete (Deck Γ) l
    letI := CoherentLift.lift_free (Deck Γ) l
    let K := CoreCover.coreDomain (Deck Γ)
    ∀ (o : ℍ) (_ho : o ∈ interior K) (_hgeo : LocallyGeodesicBoundary K)
      (_hB : IsCompact (boundary l.group K))
      (_hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤),
      (N.curves.short T).card ≤ primitiveCountBound (4 * Real.pi * (N.negativeEuler : ℝ)) T := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.lift_free (Deck Γ) l
  dsimp only
  intro o ho hgeo hB hf
  let K := CoreCover.coreDomain (Deck Γ)
  let hi := FGCore.core_invariant (Deck Γ) l
  let hc := CoreCover.coreDomain_closed (Deck Γ)
  let hv := CoreCover.coreDomain_convex (Deck Γ)
  let M := CoreDoubleSeam.borderedGeometry l.group K hi hc hv hgeo o ho hB hf
  let D := CoreDoubleSeam.doublingClassics l.group K hi hc hv hgeo o ho hB hf
  have Meq := CoreDoubleSeam.borderedGeometry_surface l.group K hi hc hv hgeo o ho hB hf
  let M₀ : CoreCoordinateRealization M.surface Γ := by
    rw [show M.surface = _ from Meq]
    exact canonicalCoreCoordinates Γ l N₀.geometry ⟨o, ho⟩ hgeo hf
  rw [sameMarked_short_card_eq N₀ M₀]
  have hne := sameMarked_negativeEuler_eq N₀ M₀
  exact (short_card_le_double M D T).trans
    (complete_short_card_bound D.curves D.packing _ _ (double_area_bound M D _ hne.ge))

end WP.V5.Spectral.ActualTraceReview
