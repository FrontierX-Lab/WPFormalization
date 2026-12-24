import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Area

/-! Once the original developed projection covers the quotient, its only
points outside the open triangle images come from area-zero sides. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot CanonicalGraftAtlas OpeningHead StarAddressCompletion
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem triangleBoundary_null :
    volume (triangleRegion \ developedTriangleInterior) = 0 :=
  ae_le_set.mp triangleRegion_ae_eq_developedInterior.le

/-- Surjectivity of the original development suffices for exact measure
preservation on the original unnormalized area. -/
theorem graftOrbitMap_measurePreserving_of_surjective (g : GraftedData)
    (G : GraftMetricRegularity g) (hS : Function.Surjective (graftOrbitMap g G)) :
    MeasurePreserving (graftOrbitMap g G) (graftedArea g G) (area (canonicalGraftGroup g)) := by
  classical
  let Γ := canonicalGraftGroup g
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : Countable (GraftVertex g) := (vertexAddress_injective g).countable
  let U : Set (OrbitSurface Γ) := ⋃ v : GraftVertex g, graftOrbitTile g v
  have hU : IsOpen U := isOpen_iUnion (isOpen_graftOrbitTile g)
  let K := triangleRegion \ developedTriangleInterior
  have hK : MeasurableSet K :=
    triangleRegion_measurable.diff isOpen_developedTriangleInterior.measurableSet
  let P (p : GraftVertex g × Deck Γ) : PSL2 := (p.2 : PSL2) * (canonicalGraftAtlas g).chart p.1
  let T (p : GraftVertex g × Deck Γ) : Set ℍ := (fun x : ℍ => (P p)⁻¹ • x) ⁻¹' K
  have hT (p : GraftVertex g × Deck Γ) : volume (T p) = 0 :=
    ((WP.V5.RootedHolonomy.measurePreserving_psl (P p)⁻¹).measure_preimage
      hK.nullMeasurableSet).trans triangleBoundary_null
  have hCover : projection Γ ⁻¹' Uᶜ ⊆ ⋃ p, T p := by
    intro z hz
    obtain ⟨x,hx⟩ := hS (projection Γ z)
    let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
    obtain ⟨⟨v,q⟩,rfl⟩ := SeparationQuotient.surjective_mk x
    change graftOrbitMap g G (graftPiece g G v q) = projection Γ z at hx
    rw [graftOrbitMap_piece] at hx
    obtain ⟨a,ha⟩ := (projection_eq_iff Γ _ _).mp hx
    have hq : q.val ∉ developedTriangleInterior := by
      intro hIn
      apply hz
      apply mem_iUnion.mpr
      exact ⟨v,_,⟨q.val,hIn,rfl⟩,hx⟩
    refine mem_iUnion.mpr ⟨(v,a),?_⟩
    change (P (v,a))⁻¹ • z ∈ K
    have hAct : z = P (v,a) • q.val := by
      change z = ((a : PSL2) * (canonicalGraftAtlas g).chart v) • q.val
      rw [mul_smul]
      exact ha.symm
    rw [hAct,inv_smul_smul]
    exact ⟨q.property,hq⟩
  have hNull : area Γ Uᶜ = 0 := by
    rw [area,Measure.map_apply (measurable_projection Γ) hU.isClosed_compl.measurableSet,
      Measure.restrict_apply (measurable_projection Γ hU.isClosed_compl.measurableSet)]
    exact measure_mono_null (inter_subset_left.trans hCover) (measure_iUnion_null hT)
  refine ⟨(continuous_graftOrbitMap g G).measurable,?_⟩
  rw [graftOrbitMap_area_restrict]
  have hAll : U =ᵐ[area Γ] univ :=
    (subset_univ U).eventuallySubset.antisymm
      (ae_le_set.mpr (by
        rw [show (univ : Set (OrbitSurface Γ)) \ U = Uᶜ by ext x; simp]
        exact hNull))
  rw [Measure.restrict_congr_set hAll,Measure.restrict_univ]

end WP.V5.Brownian.BC.GraftDeterministic
