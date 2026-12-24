import Papers.WP.Proof.Local.JointCarrierTopology.Proper
import Papers.WP.Proof.Local.JointCarrierTopology.Types
import Papers.WP.Proof.Local.SupportCosets.Reference
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.JointTopology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportCosets WP.V5.Stage1.NonsimpleArea
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D)

lemma support_intrinsicInterior_nonempty :
    (intrinsicInterior (clusterSupport B hc h W D SP s.val s.property).piece.model).Nonempty := by
  obtain ⟨p,hp⟩:=filledInterior_nonempty B hc h W D SP s
  change p∈(clusterSupport B hc h W D SP s.val s.property).piece.point ''
    intrinsicInterior (clusterSupport B hc h W D SP s.val s.property).piece.model at hp
  obtain ⟨q,hq,_he⟩:=hp
  exact ⟨q,hq⟩

/-- Genuine positivity/stability for this actual nonannular word-cluster
support; the singleton area theorem is NOT used. -/
theorem support_positive_stable_type :
    0<(clusterSupport B hc h W D SP s.val s.property).piece.model.negativeEuler ∧
    3≤2*(clusterSupport B hc h W D SP s.val s.property).piece.model.genus+
      (clusterSupport B hc h W D SP s.val s.property).piece.model.cusps+
      (clusterSupport B hc h W D SP s.val s.property).piece.model.boundaries := by
  have hm:=negativeEuler_pos_of_intrinsicInterior_nonempty _ (support_intrinsicInterior_nonempty B hc h W D SP s)
  have he:=(clusterSupport B hc h W D SP s.val s.property).piece.model.euler_eq
  omega

/-- True ambient-area monotonicity for the SAME original support. This
only gives a source-dependent cap, not a uniform joint-word area estimate. -/
lemma support_area_le_ambient :
    (clusterSupport B hc h W D SP s.val s.property).piece.model.surface.area univ≤B.surface.area univ := by
  rw [←(clusterSupport B hc h W D SP s.val s.property).region.area_image]
  exact measure_mono (subset_univ _)

theorem support_type_bounds_from_area (A : ℝ)
    (hArea : (clusterSupport B hc h W D SP s.val s.property).piece.model.surface.area univ≤ENNReal.ofReal A) :
    carrierType (clusterSupport B hc h W D SP s.val s.property).piece.model∈typeBox A ∧
    (clusterSupport B hc h W D SP s.val s.property).piece.model.negativeEuler≤eulerCap A ∧
    2*(clusterSupport B hc h W D SP s.val s.property).piece.model.genus+
      (clusterSupport B hc h W D SP s.val s.property).piece.model.cusps+
      (clusterSupport B hc h W D SP s.val s.property).piece.model.boundaries≤eulerCap A+2 := by
  have hm:=(support_positive_stable_type B hc h W D SP s).1
  exact ⟨carrierType_mem_typeBox _ A hArea hm,
    negativeEuler_le_of_physical_area _ A hArea,
    complexity_le_of_negativeEuler_le _ _ (negativeEuler_le_of_physical_area _ A hArea)⟩

/-- An unconditional finite type box for one fixed finite-area source.
Its cap depends on that source area and is EXPLICITLY not uniform before g. -/
theorem support_type_in_source_dependent_box :
    carrierType (clusterSupport B hc h W D SP s.val s.property).piece.model∈
      typeBox ((B.surface.area univ).toReal) := by
  have hA : (clusterSupport B hc h W D SP s.val s.property).piece.model.surface.area univ≤
      ENNReal.ofReal ((B.surface.area univ).toReal) := by
    rw [ENNReal.ofReal_toReal B.surface.finite_area]
    exact support_area_le_ambient B hc h W D SP s
  exact (support_type_bounds_from_area B hc h W D SP s _ hA).1

theorem support_large_genus_from_area (A : ℝ)
    (hArea : (clusterSupport B hc h W D SP s.val s.property).piece.model.surface.area univ≤ENNReal.ofReal A)
    (g : ℕ) (hg : B.genus=g) (hk : B.boundaries=0) (hlarge : eulerCap A+2<g) :
    filledInterior B hc h W D SP s≠univ ∧
    0<(clusterSupport B hc h W D SP s.val s.property).piece.model.boundaries ∧
    (clusterSupport B hc h W D SP s.val s.property).piece.model.genus+
      (clusterSupport B hc h W D SP s.val s.property).piece.model.boundaries<g := by
  exact piece_large_genus_from_area B hc _ (clusterSupport B hc h W D SP s.val s.property).region
    (filledInterior_nonempty B hc h W D SP s) A hArea g hg hk hlarge

/-- The author's Lambda0 has a fixed real-radius extension. This is only
an explicit constant definition; no joint area inequality is asserted here. -/
def jointGraphLengthBudget (j : ℕ) (R : ℝ) : ℝ:=
  2*max R 0*(2*(j:ℝ)+(2*(j:ℝ))^2)

def jointAreaBudget (j : ℕ) (R : ℝ) : ℝ:=2*jointGraphLengthBudget j R

/-- The finite family is fixed before the source surface. The REQUIRED
quantitative premise is labelled transparently as the still-own joint AREA
obligation; it is not reclassified as a normal/classical interface field. -/
theorem uniform_joint_type_box_from_area (j : ℕ) (R : ℝ) :
    ∃ F : Finset (ℕ×ℕ×ℕ),F.card≤(eulerCap (jointAreaBudget j R)+3)^3 ∧
      ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
        (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
        (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D),
        (clusterSupport B hc h W D SP s.val s.property).piece.model.surface.area univ≤
          ENNReal.ofReal (jointAreaBudget j R)→
        carrierType (clusterSupport B hc h W D SP s.val s.property).piece.model∈F := by
  refine ⟨typeBox (jointAreaBudget j R),typeBox_card_bound _,?_⟩
  intro B hc h W D SP s hArea
  exact (support_type_bounds_from_area B hc h W D SP s _ hArea).1

end WP.V5.Stage1.JointTopology
