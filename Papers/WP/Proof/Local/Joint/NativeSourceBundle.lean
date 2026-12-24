import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeRegularity
import Papers.WP.Proof.Local.Joint.SourceBundle
import Papers.WP.Proof.Geometry.PackingLocalArea

/-! The native source metric and physical measure are obtained from the
actual deck presentation. The parameterwise Chabauty measurability of the
source family is the remaining chart input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory

namespace WP.V5.Stage1.NativeQuotient
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.External WP.External.HyperbolicPacking

/-- Actual Poincaré area on the native PSL quotient agrees with the source
local area on every Borel set. The original point isometry and same source
are used throughout. -/
theorem sourceAreaCompatibility (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (hΓ : QuotientGeometrySpecification (sourceGroup S h)) :
    SourceAreaCompatibility S hc h hΓ := by
  dsimp only [SourceAreaCompatibility]
  let metric := metricSpaceFromSpecification (sourceGroup S h) hΓ
  let : MetricSpace (OrbitSurface (sourceGroup S h)) := metric
  let : TopologicalSpace (OrbitSurface (sourceGroup S h)) :=
    metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : BorelSpace (OrbitSurface (sourceGroup S h)) := by
    change @BorelSpace (OrbitSurface (sourceGroup S h))
      (metricSpaceFromSpecification (sourceGroup S h) hΓ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    rw [WP.V5.Local.Statements.quotient_native_topology]
    infer_instance
  let E := WP.V5.Local.Joint.sourceIsometry S hc h hΓ
  let Γ := sourceGroup S h
  let D := dirichletDomain Γ
  have hproj (z : ℍ) : E.symm (projection Γ z) = S.project z := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (sourceIsometry_projection S hc h hΓ z).symm
  have ⟨hD, hDin, hDsurj, _⟩ := hΓ.2.2.2.2
  have hinj : Set.InjOn S.project D := by
    intro z hz w hw he
    apply hDin hz hw
    rw [← hproj, ← hproj] at he
    exact E.symm.injective he
  have himage : S.project '' D = univ := by
    have hp : S.project = E.symm ∘ projection Γ := funext fun z => (hproj z).symm
    calc
      _ = E.symm '' (projection Γ '' D) := by rw [hp, Set.image_image]; rfl
      _ = E.symm '' univ := congrArg (fun U : Set (OrbitSurface Γ) => E.symm '' U) hDsurj
      _ = univ := by rw [Set.image_univ, E.symm.surjective.range_eq]
  have hInverse : MeasurePreserving E.symm (area Γ) S.area := by
    refine ⟨E.symm.continuous.measurable, ?_⟩
    ext t ht
    rw [Measure.map_apply E.symm.continuous.measurable ht]
    change ((volume.restrict D).map (projection Γ)) (E.symm ⁻¹' t) = S.area t
    rw [Measure.map_apply (measurable_projection Γ) (E.symm.continuous.measurable ht)]
    have he : projection Γ ⁻¹' (E.symm ⁻¹' t) = S.project ⁻¹' t := by
      ext z
      simp only [Set.mem_preimage, hproj]
    rw [he]
    have hAt : MeasurableSet (S.project ⁻¹' t ∩ D) :=
      ((S.continuous_project hc).measurable ht).inter hD
    rw [Measure.restrict_apply ((S.continuous_project hc).measurable ht)]
    have harea := S.area_image_of_injOn hc hAt (hinj.mono inter_subset_right)
    rw [Set.image_preimage_inter, himage, inter_univ] at harea
    exact harea.symm
  exact MeasurePreserving.symm E.symm.toHomeomorph.toMeasurableEquiv hInverse

/-- Build the common source bundle on the same ambient WP family from
measurability of its actual deck groups. The other fields follow from the
native geometry and the source's ordinary local area normalization. -/
theorem sourceBundle_of_measurableDeck {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (hcomplete : CompleteAmbient A)
    (hGroup : ∀ g n, WP.Stable g n → Measurable
      (fun X : G.Moduli g n (fun _ => 0) =>
        (sourceGroup (A.model g n X).surface
          (CollarLifted.actual_sourceDeck_regularity (A.model g n X).surface)).val)) :
    SourceBundle A hcomplete where
  regularity g n _ X := CollarLifted.actual_sourceDeck_regularity (A.model g n X).surface
  geometry g n _ X := quotientGeometrySpecification
    (sourceGroup (A.model g n X).surface
      (CollarLifted.actual_sourceDeck_regularity (A.model g n X).surface))
  areaCompatibility g n _ X := sourceAreaCompatibility (A.model g n X).surface
    (hcomplete g n X) _ _
  measurableGroup := hGroup

end WP.V5.Stage1.NativeQuotient
