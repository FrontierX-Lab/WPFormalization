import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginJointSection
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSectionArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereLeafTimeLimit

/-! The jointly Borel origin lift acts on precisely the Dirichlet area
sample used by the original strict finite WP leaf-time law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

/-- Replacing the original upstairs Dirichlet representative by the
jointly Borel nearest-origin lift sends the original normalized full-area
kernel to the normalized area of its actual one-period developed domain. -/
theorem fullAreaUpstairsKernel_map_finiteOriginLift (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let R := F.realize t
    let Γ := finiteCofiniteGroup F t
    let S := originSectionRegion R.cusps.lift.group (finiteOriginUnitFrame t R)
    (fullAreaUpstairsKernel Γ).map (fun z => finiteOriginLift F (t,z)) =
      (area Γ.val univ)⁻¹ • (volume : Measure ℍ).restrict S := by
  intro R Γ S
  let l := R.cusps.lift
  let : DiscreteTopology l.group := R.cusps.discrete
  let : IsCancelSMul l.group ℍ := R.cusps.free
  let P := finiteOriginUnitFrame t R
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let e := originSectionEquiv l.group P p hp hForm
  let s (q : OrbitSurface Γ.val) :=
    (e.symm ((liftEquiv Γ.val l).symm q)).val
  have hS (q : OrbitSurface Γ.val) : s q ∈ S :=
    (e.symm ((liftEquiv Γ.val l).symm q)).property
  have hs : Measurable s :=
    measurable_subtype_coe.comp (e.symm.measurable.comp
      (liftEquiv_symm_continuous Γ.val l).measurable)
  have hProj (q : OrbitSurface Γ.val) : projection Γ.val (s q) = q := by
    change liftForward Γ.val l (e (e.symm ((liftEquiv Γ.val l).symm q))) = q
    rw [e.apply_symm_apply]
    exact (liftEquiv Γ.val l).apply_symm_apply q
  have hLift : (fun z => finiteOriginLift F (t,z)) = s ∘ projection Γ.val := by
    funext z
    exact finiteOriginLift_eq_of_mem_originSection F (t,z) (hS (projection Γ.val z))
      (hProj (projection Γ.val z))
  let V : Measure ℍ := volume.restrict S
  have hArea : V.map (projection Γ.val) = area Γ.val :=
    originSectionRegion_map_area l P p hp hForm
  have hId : (s ∘ projection Γ.val) =ᵐ[V] id := by
    have hMeas := measurableSet_originSectionRegion l.group P
    filter_upwards [ae_restrict_mem hMeas] with z hz
    apply originSectionRegion_injOn l.group P (hS (projection Γ.val z)) hz
    apply (liftForward_bijective Γ.val l).injective
    exact hProj (projection Γ.val z)
  have hTransfer : (area Γ.val).map s = V := by
    rw [← hArea, Measure.map_map hs (measurable_projection Γ.val),
      Measure.map_congr hId, Measure.map_id]
  rw [hLift, ← Measure.map_map hs (measurable_projection Γ.val),
    fullAreaUpstairsKernel_map_projection, Representation.areaRootLaw,
    Measure.map_smul _ hs.aemeasurable, hTransfer]

/-- A jointly varying monotone contour in this exact frame can read the
original area sample by its geometric abscissa, with no extra section choice. -/
theorem measurable_finiteOriginContourTime (F : ClassicalFiniteGeometrySource)
    (abscissa : StrictFiniteTree 0 → I → ℝ)
    (hMono : ∀ t, Monotone (abscissa t))
    (hMeas : ∀ u, Measurable (fun t => abscissa t u)) :
    Measurable (fun x : StrictFiniteTree 0 × ℍ => developedContourTime (abscissa x.1)
      (((finiteOriginUnitFrame x.1 (F.realize x.1))⁻¹) • finiteOriginLift F x).re) :=
  (measurable_developedContourTime abscissa hMono hMeas).comp
    (measurable_fst.prodMk (measurable_finiteOriginLiftAbscissa F))

/-- The time law before leaf rounding is exactly the pushforward of
original area on the canonical developed domain. This uses the original
normalizing area and the fixed original WP conditional sample. -/
theorem fullAreaContourTimeKernel_apply_finiteOriginReadout (F : ClassicalFiniteGeometrySource)
    (hGroup : Measurable (finiteCofiniteGroup F))
    (abscissa : StrictFiniteTree 0 → I → ℝ)
    (hMono : ∀ t, Monotone (abscissa t))
    (hMeas : ∀ u, Measurable (fun t => abscissa t u)) (t : StrictFiniteTree 0) :
    let R := F.realize t
    let Γ := finiteCofiniteGroup F t
    let P := finiteOriginUnitFrame t R
    let S := originSectionRegion R.cusps.lift.group P
    let time (u : StrictFiniteTree 0) (z : ℍ) :=
      developedContourTime (abscissa u) (((finiteOriginUnitFrame u (F.realize u))⁻¹) • z).re
    fullAreaContourTimeKernel (finiteCofiniteGroup F) hGroup
      (fun x => time x.1 (finiteOriginLift F x)) t =
      (((area Γ.val univ)⁻¹ • (volume : Measure ℍ).restrict S) : Measure ℍ).map (time t) := by
  intro R Γ P S time
  let f (x : StrictFiniteTree 0 × ℍ) := time x.1 (finiteOriginLift F x)
  have hf : Measurable f := measurable_finiteOriginContourTime F abscissa hMono hMeas
  have hTime : Measurable (time t) := by
    have hA := (measurable_developedContourTime (fun _ : ℍ => abscissa t)
      (fun _ => hMono t) (fun _ => measurable_const))
    exact hA.comp (measurable_id.prodMk ((UpperHalfPlane.continuous_re.comp
      (isometry_smul ℍ P⁻¹).continuous).measurable))
  have hLift : Measurable (fun z => finiteOriginLift F (t,z)) :=
    (measurable_finiteOriginLift F).comp (measurable_const.prodMk measurable_id)
  rw [fullAreaContourTimeKernel_apply (finiteCofiniteGroup F) hGroup f hf,
    show (fun z => f (t,z)) = time t ∘ (fun z => finiteOriginLift F (t,z)) by rfl,
    ← Measure.map_map hTime hLift, fullAreaUpstairsKernel_map_finiteOriginLift F t]

end WP.V5.Brownian.BC
