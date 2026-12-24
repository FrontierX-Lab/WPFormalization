import Papers.WP.Proof.Geometry.CoherentSL.Source

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint Set MeasureTheory
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel

/-- The ACTUAL source area equals the normalized Poincare quotient area on
all measurable sets. A proved exact transversal and the original local_area
axiom give this; no scalar-only normalization or area-compatibility field is
assumed. This is surface area, not a Weil--Petersson measure on moduli. -/
theorem sourceIsometry_area (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    MeasurePreserving (sourceIsometry S hc l) (OrbitSurface.area l.group) S.area := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  let E := sourceIsometry S hc l
  let D := OrbitSurface.fundamentalDomain l.group
  have hD : MeasurableSet D := OrbitSurface.measurable_fundamentalDomain l.group
  have hinj : Set.InjOn S.project D := by
    intro z hz w hw he
    apply OrbitSurface.injOn_fundamentalDomain l.group hz hw
    apply E.injective
    exact he
  have himage : S.project '' D=univ := by
    calc
      _ = E '' (OrbitSurface.projection l.group '' D) := by rw [Set.image_image]; rfl
      _ = E '' univ := by rw [OrbitSurface.image_fundamentalDomain]
      _ = univ := by rw [Set.image_univ,E.surjective.range_eq]
  refine ⟨E.continuous.measurable,?_⟩
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply E.continuous.measurable ht,
    OrbitSurface.area_apply l.group (E.continuous.measurable ht)]
  change volume (S.project ⁻¹' t ∩ D)=S.area t
  have hAt : MeasurableSet (S.project ⁻¹' t ∩ D) :=
    ((S.continuous_project hc).measurable ht).inter hD
  have hAi : Set.InjOn S.project (S.project ⁻¹' t ∩ D) := hinj.mono inter_subset_right
  have hIt : S.project '' (S.project ⁻¹' t ∩ D)=t := by
    rw [Set.image_preimage_inter,himage,inter_univ]
  have harea := S.area_image_of_injOn hc hAt hAi
  rw [hIt] at harea
  exact harea.symm

/-- Finite ACTUAL quotient area is inherited from the fixed source area,
so the existing finite-area SL geometric constructors can really be used. -/
theorem source_lift_finite_area (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    OrbitSurface.area l.group univ ≠ ⊤ := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  have he : OrbitSurface.area l.group univ=S.area univ := by
    have h := (sourceIsometry_area S hc l).measure_preimage (s := univ) MeasurableSet.univ
    rw [Set.preimage_univ] at h
    exact h
  rw [he]
  exact S.finite_area

/-- The complete source's actual local Poincare area forces nonzero total
mass. This is independent of genus metadata and numerical volume formulas. -/
theorem source_area_ne_zero (S : QuotientSurface.{u}) (hc : S.domain=univ) :
    S.area univ ≠ 0 := by
  obtain ⟨r,hr,_,_,harea⟩ := S.local_area UpperHalfPlane.I (by simp [hc])
  have hball : 0 < volume (Metric.ball UpperHalfPlane.I r) := by
    rw [WP.Geometry.HyperbolicArea.volume_ball _ _ hr.le]
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))
  have he := harea (Metric.ball UpperHalfPlane.I r) Subset.rfl measurableSet_ball
  have htotal : 0 < S.area univ := hball.trans_le (by
    rw [←he]
    exact measure_mono (subset_univ _))
  exact ne_of_gt htotal

/-- The same actual coherent SL quotient has positive as well as finite
area; no artificial mass normalization is introduced. -/
theorem source_lift_area_ne_zero (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    OrbitSurface.area l.group univ ≠ 0 := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  have he : OrbitSurface.area l.group univ=S.area univ := by
    have h := (sourceIsometry_area S hc l).measure_preimage (s := univ) MeasurableSet.univ
    rw [Set.preimage_univ] at h
    exact h
  rw [he]
  exact source_area_ne_zero S hc

end WP.V5.Stage1.CoherentLift
