import Papers.WP.Proof.Local.JointAreaSource.ActualArea
import Papers.WP.Proof.Local.JointAreaSource.Statement

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.JointAreaSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.FinitePrimitive
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration

/-- INTERNAL computed-creator adapter. The public source theorem below
quantifies the raw support data existentially instead of exposing this
computed classical creator in its TYPE. Area/perimeter/complexity are all
proved on the same actual original support and the same word budget. -/
theorem actual_tuple_cluster_area_perimeter_complexity
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (R : ℝ) (hR : 0 ≤ R) (hshort : ∀ i, displacement (a i) ≤ R)
    (s : SupportCluster B hc h (shortBasedWords a) D) :
    let Q := clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
    let Lambda0 := 2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
    Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2*Lambda0) ∧
      boundaryLength Q.piece.boundary ≤ 2*Lambda0 ∧
      0 < Q.piece.model.negativeEuler ∧
      2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries ≤
        Nat.ceil (max (2*Lambda0) 0/(2*Real.pi))+2 := by
  let F := clusterCurves B hc h (shortBasedWords a) D s.val
  have hF : F.Nonempty := clusterCurves_nonempty B hc h (shortBasedWords a) D s.val
  have hconn : IsPreconnected (carrier B F) := clusterCurves_preconnected B hc h (shortBasedWords a) D s.val
  let N := catalogueNetwork B hc l F
  let : PreconnectedSpace N.support := catalogueNetwork_preconnected B hc l F hconn
  let Q := clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
  let Lambda0 := 2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
  have hactual := actual_catalogue_area_le_twice_original_periods B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property
  have heq := JointAreaAssembly.actual_catalogue_area_eq_supportingPieceData B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property Q
  have hArea : Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2*Lambda0) := by
    rw [heq] at hactual
    have hl := WP.V5.JointPerimeter.tuple_cluster_length_le B hc h a D R hR hshort s.val
    calc
      _ ≤ 2*ENNReal.ofReal (∑ gamma ∈ F, B.curves.length gamma) := hactual
      _ ≤ 2*ENNReal.ofReal Lambda0 :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hl)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
  have hp := WP.V5.JointPerimeter.tuple_support_perimeter_le B hc h l a D R hR hshort s
  have hpos := (JointTopology.support_positive_stable_type B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s).1
  have ht := (JointTopology.support_type_bounds_from_area B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s (2*Lambda0) hArea).2.2
  refine ⟨hArea,?_,hpos,?_⟩
  · change boundaryLength Q.piece.boundary ≤ 2*Lambda0
    convert hp using 1
    dsimp only [Lambda0]
    ring
  · simpa only [JointTopology.eulerCap] using ht

end WP.V5.Stage1.JointAreaSource
