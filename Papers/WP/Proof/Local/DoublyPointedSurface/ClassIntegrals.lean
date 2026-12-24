import Papers.WP.Proof.Local.DoublyPointedSurface.Countability
import Papers.WP.Proof.Local.QuotientMassTransport.Transport
import Papers.WP.Proof.Local.FrameCosetBorel.States

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.QuotientMassTransport WP.V5.MeasuredGeometry

/-- Choice defines only a scalar representative formula below. No measurable
group selector or inverse of the unframed quotient is claimed. -/
def classRepresentative (C : QuotientClassicalGeometry) (x : HyperbolicClass C) : SurfaceGroup :=
  Classical.choose x.property

theorem classRepresentative_spec (C : QuotientClassicalGeometry) (x : HyperbolicClass C) :
    quotientClass C (classRepresentative C x)=x.val := Classical.choose_spec x.property

/-- Full measured-isometry equivalence of the OLD unframed quotient gives
scalar-integral independence; no full-isometry/group-conjugacy converse. -/
theorem actual_left_integral_eq_of_class_eq (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2)))
    (Γ Δ : SurfaceGroup) (h : quotientClass C Γ=quotientClass C Δ) :
    (∫⁻ q, m Γ (root Γ) q ∂area Γ)=∫⁻ q, m Δ (root Δ) q ∂area Δ := by
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
  obtain ⟨e,hr,ha⟩ := (ProperZero.proper_quotient_relation_bridges
    (quotientPointed C Γ) (quotientPointed C Δ)).1.mp h
  change e (root Γ)=root Δ at hr
  have hmp : MeasurePreserving (e : OrbitSurface Γ → OrbitSurface Δ) (area Γ) (area Δ) :=
    ⟨e.continuous.measurable,ha⟩
  have hf : Measurable (fun q : OrbitSurface Δ => m Δ (root Δ) q) :=
    measurable_quotient_of_pullback C Δ _ (hB.comp (measurable_const.prodMk measurable_id))
  have he (q : OrbitSurface Γ) : m Δ (root Δ) (e q)=m Γ (root Γ) q := by
    exact (congrArg (fun p : OrbitSurface Δ => m Δ p (e q)) hr.symm).trans
      (hm Γ Δ e hmp (root Γ) q)
  calc
    _ = ∫⁻ q, m Δ (root Δ) (e q) ∂area Γ := lintegral_congr (fun q => (he q).symm)
    _ = _ := hmp.lintegral_comp hf

theorem actual_right_integral_eq_of_class_eq (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2)))
    (Γ Δ : SurfaceGroup) (h : quotientClass C Γ=quotientClass C Δ) :
    (∫⁻ q, m Γ q (root Γ) ∂area Γ)=∫⁻ q, m Δ q (root Δ) ∂area Δ := by
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
  obtain ⟨e,hr,ha⟩ := (ProperZero.proper_quotient_relation_bridges
    (quotientPointed C Γ) (quotientPointed C Δ)).1.mp h
  change e (root Γ)=root Δ at hr
  have hmp : MeasurePreserving (e : OrbitSurface Γ → OrbitSurface Δ) (area Γ) (area Δ) :=
    ⟨e.continuous.measurable,ha⟩
  have hf : Measurable (fun q : OrbitSurface Δ => m Δ q (root Δ)) :=
    measurable_quotient_of_pullback C Δ _
      ((measurable_swapped_pair_pullback C m hm hB).comp (measurable_const.prodMk measurable_id))
  have he (q : OrbitSurface Γ) : m Δ (e q) (root Δ)=m Γ q (root Γ) := by
    exact (congrArg (fun p : OrbitSurface Δ => m Δ (e q) p) hr.symm).trans
      (hm Γ Δ e hmp q (root Γ))
  calc
    _ = ∫⁻ q, m Δ (e q) (root Δ) ∂area Γ := lintegral_congr (fun q => (he q).symm)
    _ = _ := hmp.lintegral_comp hf

def classLeftIntegral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (x : HyperbolicClass C) : ℝ≥0∞ :=
  ∫⁻ q, m (classRepresentative C x) (root (classRepresentative C x)) q ∂area (classRepresentative C x)

def classRightIntegral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (x : HyperbolicClass C) : ℝ≥0∞ :=
  ∫⁻ q, m (classRepresentative C x) q (root (classRepresentative C x)) ∂area (classRepresentative C x)

theorem classLeftIntegral_source (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2)))
    (Γ : SurfaceGroup) :
    classLeftIntegral C m (hyperbolicQuotientClass C Γ)=∫⁻ q, m Γ (root Γ) q ∂area Γ :=
  actual_left_integral_eq_of_class_eq C m hm hB _ Γ
    (classRepresentative_spec C (hyperbolicQuotientClass C Γ))

theorem classRightIntegral_source (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2)))
    (Γ : SurfaceGroup) :
    classRightIntegral C m (hyperbolicQuotientClass C Γ)=∫⁻ q, m Γ q (root Γ) ∂area Γ :=
  actual_right_integral_eq_of_class_eq C m hm hB _ Γ
    (classRepresentative_spec C (hyperbolicQuotientClass C Γ))

theorem hyperbolicQuotientClass_surjective (C : QuotientClassicalGeometry) :
    Function.Surjective (hyperbolicQuotientClass C) := by
  intro x
  obtain ⟨Γ,hΓ⟩ := x.property
  exact ⟨Γ,Subtype.ext hΓ⟩

theorem measurable_classLeftIntegral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    Measurable (classLeftIntegral C m) := by
  let _ := FrameCoset.actual_surfaceGroup_standardBorel
  let _ := hyperbolicClass_countablySeparated C
  apply (Measurable.measurable_comp_iff_of_surjective
    (measurable_hyperbolicQuotientClass C) (hyperbolicQuotientClass_surjective C)).mp
  convert measurable_actual_left_integral C m hB using 1
  exact funext (classLeftIntegral_source C m hm hB)

theorem measurable_classRightIntegral (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    Measurable (classRightIntegral C m) := by
  let _ := FrameCoset.actual_surfaceGroup_standardBorel
  let _ := hyperbolicClass_countablySeparated C
  apply (Measurable.measurable_comp_iff_of_surjective
    (measurable_hyperbolicQuotientClass C) (hyperbolicQuotientClass_surjective C)).mp
  convert measurable_actual_right_integral C m hm hB using 1
  exact funext (classRightIntegral_source C m hm hB)

end WP.V5.Local.DoubleSurface
