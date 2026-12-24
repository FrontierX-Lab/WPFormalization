import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.PhysicalArea

/-! Packing the original disjoint pants assigned to a single collision carrier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.Critical.PantsCluster WP.V5.Stage1.LeafNeighborhood
open scoped ENNReal Classical BigOperators

/-- In a fixed actual cut the distinct two-cusp pants leaves have pairwise
disjoint physical interiors, each of area (2pi). If the leaves assigned to
one collision carrier lie in its open image, their number is at most its
negative Euler characteristic. The waist may lie on the carrier boundary. -/
theorem actual_pants_leaves_per_collision_carrier_le
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n k : ℕ} (X : G.Moduli g n (fun _ => 0)) (κ : Fin k → H.Primitive g n X)
    (o : T.Orbit g n k) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (Q : IntrinsicPiece (A.model g n X)) (QD : IntrinsicRegionData (A.model g n X) Q)
    (s : Finset (Fin k))
    (hcontain : ∀ i ∈ s, ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model ⊆
          Q.point '' intrinsicInterior Q.model) :
    s.card ≤ Q.model.negativeEuler := by
  let B := A.model g n X
  let R := Cuts.cut o X κ hκ
  let Y (i : Fin k) := (R.piece (leaf i)).point '' intrinsicInterior (R.piece (leaf i)).model
  let U := Q.point '' intrinsicInterior Q.model
  have hdis : (s : Set (Fin k)).PairwiseDisjoint Y := by
    intro i _ j _ hij
    exact cutComponent_interior_images_disjoint A R (leaf i) (leaf j)
      ((pantsLeaf_injective (T.cut o) leaf hleaf).ne hij)
  have hmeas (i : Fin k) (_hi : i ∈ s) : MeasurableSet (Y i) :=
    (R.piece (leaf i)).image_open.measurableSet
  have hArea (i : Fin k) : B.surface.area (Y i) = ENNReal.ofReal (2 * Real.pi) :=
    (Cuts.region o X κ hκ (leaf i)).area_image.trans
      (original_pants_leaf_area A T AC Cuts o X κ hκ i (leaf i) (hleaf i))
  have hsubset : (⋃ i ∈ s, Y i) ⊆ U :=
    iUnion₂_subset (fun i hi => hcontain i hi)
  have hsum := measure_mono (μ := B.surface.area) hsubset
  rw [measure_biUnion_finset hdis hmeas] at hsum
  change _ ≤ B.surface.area (Q.point '' intrinsicInterior Q.model) at hsum
  rw [QD.area_image,Q.model.gauss_bonnet] at hsum
  simp only [hArea, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [←ENNReal.ofReal_natCast, ←ENNReal.ofReal_mul (Nat.cast_nonneg s.card),
    mul_comm (s.card : ℝ)] at hsum
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
  exact_mod_cast (le_of_mul_le_mul_left hreal (by positivity : 0 < 2 * Real.pi))

end WP.V5.Stage1.FixedEnergy
