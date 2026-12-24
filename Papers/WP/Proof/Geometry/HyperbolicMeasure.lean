import Papers.WP.Proof.Geometry.HyperbolicFundamentalDomain
import Math.Geometry.PoincareAreaBasic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Hyperbolic area on the actual orbit surface

The measure is obtained by restricting the actual upper-half-plane area
`dx dy / y²` to a Borel fundamental domain and pushing it to the existing orbit
surface. Independence of the domain and area preservation on injective pieces
are proved using the action on the same upper-half-plane objects.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Topology Metric MeasureTheory Set

namespace WP.Geometry.HyperbolicModel.OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

instance instCountableSubtypeSpecialLinearGroupFinOfNatNatRealMemSubgroupOfDiscreteTopology [DiscreteTopology Γ] : Countable Γ := by
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : SecondCountableTopology SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.secondCountableTopology
  exact countable_of_Lindelof_of_discrete

instance instSMulInvariantMeasureSubtypeSpecialLinearGroupFinOfNatNatRealMemSubgroupUpperHalfPlaneVolume : SMulInvariantMeasure Γ ℍ volume where
  measure_preimage_smul γ _s hs :=
    (measurePreserving_action Γ γ).measure_preimage hs.nullMeasurableSet

/-- Pushforward from a specified measurable piece upstairs. It becomes the
intrinsic quotient area once the piece is a fundamental domain. -/
def areaFrom (D : Set ℍ) : Measure (OrbitSurface Γ) :=
  Measure.map (projection Γ) (volume.restrict D)

theorem areaFrom_apply (D : Set ℍ) {s : Set (OrbitSurface Γ)} (hs : MeasurableSet s) :
    areaFrom Γ D s = volume (projection Γ ⁻¹' s ∩ D) := by
  rw [areaFrom, Measure.map_apply (measurable_projection Γ) hs,
    Measure.restrict_apply ((measurable_projection Γ) hs)]

section Discrete

variable [DiscreteTopology Γ]

/-- Domain choice does not affect the resulting measure on the existing Borel
orbit surface. No identification with a different quotient sigma algebra is used. -/
theorem areaFrom_eq {D E : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (hE : IsFundamentalDomain Γ E volume) : areaFrom Γ D = areaFrom Γ E := by
  ext s hs
  rw [areaFrom_apply Γ D hs, areaFrom_apply Γ E hs]
  apply hD.measure_set_eq hE ((measurable_projection Γ) hs)
  intro γ
  ext z
  simp only [Set.mem_preimage, projection_smul]

omit [DiscreteTopology Γ] in
theorem preimage_image_projection (s : Set ℍ) :
    projection Γ ⁻¹' (projection Γ '' s) = ⋃ γ : Γ, γ • s := by
  ext z
  constructor
  · rintro ⟨w, hw, heq⟩
    obtain ⟨γ, hγ⟩ := (projection_eq_iff Γ w z).mp heq
    exact Set.mem_iUnion.mpr ⟨γ, ⟨w, hw, hγ⟩⟩
  · intro hz
    obtain ⟨γ, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨w, hw, (projection_smul Γ γ w).symm⟩

section Free

variable [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
theorem pairwise_disjoint_translates {s : Set ℍ} (hinj : Set.InjOn (projection Γ) s) :
    Pairwise (fun γ δ : Γ => Disjoint (γ • s) (δ • s)) := by
  intro γ δ hne
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, hγx⟩ ⟨y, hy, hδy⟩
  have hxy : x = y := hinj hx hy (by
    calc
      projection Γ x = projection Γ z := by rw [← hγx, projection_smul]
      _ = projection Γ y := by rw [← hδy, projection_smul])
  subst y
  exact hne (IsCancelSMul.right_cancel γ δ x (hγx.trans hδy.symm))

/-- An injective Borel piece upstairs has exactly its physical hyperbolic area
after projection. -/
theorem areaFrom_image {D s : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
    (hs : MeasurableSet s) (hinj : Set.InjOn (projection Γ) s) :
    areaFrom Γ D (projection Γ '' s) = volume s := by
  have himage : MeasurableSet (projection Γ '' s) :=
    hs.image_of_continuousOn_injOn (continuous_projection Γ).continuousOn hinj
  rw [areaFrom_apply Γ D himage, preimage_image_projection Γ, Set.iUnion_inter]
  rw [measure_iUnion₀]
  · exact (hD.measure_eq_tsum s).symm
  · intro γ δ hne
    exact ((pairwise_disjoint_translates Γ hinj hne).mono
      Set.inter_subset_left Set.inter_subset_left).aedisjoint
  · intro γ
    exact (hs.nullMeasurableSet.smul γ).inter hD.nullMeasurableSet

/-- Projection preserves the restricted area on each injective Borel piece. -/
theorem measurePreserving_projection_restrict {D s : Set ℍ}
    (hD : IsFundamentalDomain Γ D volume) (hs : MeasurableSet s)
    (hinj : Set.InjOn (projection Γ) s) :
    MeasurePreserving (projection Γ) (volume.restrict s)
      ((areaFrom Γ D).restrict (projection Γ '' s)) := by
  refine ⟨measurable_projection Γ, ?_⟩
  ext t ht
  rw [Measure.map_apply (measurable_projection Γ) ht,
    Measure.restrict_apply ((measurable_projection Γ) ht), Measure.restrict_apply ht]
  have himage := areaFrom_image Γ hD (((measurable_projection Γ) ht).inter hs)
    (hinj.mono Set.inter_subset_right)
  rw [← himage]
  congr 1
  exact Set.image_preimage_inter (projection Γ) s t

/-- Actual hyperbolic area on the same orbit surface as the metric construction.
The fundamental domain is constructed in `HyperbolicFundamentalDomain`, not
assumed. This is surface area, not a Weil--Petersson measure on moduli. -/
def area : Measure (OrbitSurface Γ) := areaFrom Γ (fundamentalDomain Γ)

theorem area_apply {s : Set (OrbitSurface Γ)} (hs : MeasurableSet s) :
    area Γ s = volume (projection Γ ⁻¹' s ∩ fundamentalDomain Γ) :=
  areaFrom_apply Γ _ hs

theorem area_eq_map_restrict {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume) :
    area Γ = Measure.map (projection Γ) (volume.restrict D) :=
  areaFrom_eq Γ (isFundamentalDomain Γ) hD

/-- The total area equals the area of the constructed fundamental domain. No
finiteness of this number is asserted for a general discrete subgroup. -/
theorem area_univ : area Γ Set.univ = volume (fundamentalDomain Γ) := by
  rw [area_apply Γ MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.univ_inter]

theorem area_image {s : Set ℍ} (hs : MeasurableSet s)
    (hinj : Set.InjOn (projection Γ) s) : area Γ (projection Γ '' s) = volume s :=
  areaFrom_image Γ (isFundamentalDomain Γ) hs hinj

theorem measurePreserving_projection_area_restrict {s : Set ℍ} (hs : MeasurableSet s)
    (hinj : Set.InjOn (projection Γ) s) :
    MeasurePreserving (projection Γ) (volume.restrict s)
      ((area Γ).restrict (projection Γ '' s)) :=
  measurePreserving_projection_restrict Γ (isFundamentalDomain Γ) hs hinj

/-- Small balls simultaneously identify the quotient metric and quotient area
with the actual upstairs hyperbolic metric and area. -/
theorem exists_ball_projection_isometry_measurePreserving (z : ℍ) :
    ∃ r > 0, Isometry (fun x : Metric.ball z r => projection Γ (x : ℍ)) ∧
      MeasurePreserving (projection Γ) (volume.restrict (Metric.ball z r))
        ((area Γ).restrict (Metric.ball (projection Γ z) r)) := by
  obtain ⟨r, hr, hi⟩ := exists_ball_projection_isometry Γ z
  have hinj : Set.InjOn (projection Γ) (Metric.ball z r) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  refine ⟨r, hr, hi, ?_⟩
  have hm := measurePreserving_projection_area_restrict Γ isOpen_ball.measurableSet hinj
  rwa [image_ball_projection] at hm

/-- The intrinsic area has full support in the native quotient topology. -/
instance : Measure.IsOpenPosMeasure (area Γ) where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, rfl⟩ := projection_surjective Γ x
    obtain ⟨r, hr, hUball⟩ := Metric.isOpen_iff.mp hU (projection Γ z) hx
    obtain ⟨ρ, hρ, hiso⟩ := exists_ball_projection_isometry Γ z
    let t := min r ρ
    have ht : 0 < t := lt_min hr hρ
    have hsmall : Metric.ball z t ⊆ Metric.ball z ρ :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hinj : Set.InjOn (projection Γ) (Metric.ball z t) := by
      intro a ha b hb hab
      exact congrArg Subtype.val
        (hiso.injective (a₁ := ⟨a, hsmall ha⟩) (a₂ := ⟨b, hsmall hb⟩) hab)
    have hp := (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top z t ht).1
    rw [← area_image Γ Metric.isOpen_ball.measurableSet hinj, image_ball_projection] at hp
    exact ne_of_gt (hp.trans_le
      (measure_mono ((Metric.ball_subset_ball (min_le_left r ρ)).trans hUball)))

instance : IsLocallyFiniteMeasure (area Γ) where
  finiteAtNhds x := by
    obtain ⟨z, rfl⟩ := projection_surjective Γ x
    obtain ⟨r, hr, hi, _⟩ := exists_ball_projection_isometry_measurePreserving Γ z
    refine ⟨Metric.ball (projection Γ z) r, Metric.ball_mem_nhds _ hr, ?_⟩
    have hinj : Set.InjOn (projection Γ) (Metric.ball z r) := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    rw [← image_ball_projection, area_image Γ isOpen_ball.measurableSet hinj]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall z r).measure_lt_top

end Free

end Discrete

end WP.Geometry.HyperbolicModel.OrbitSurface
