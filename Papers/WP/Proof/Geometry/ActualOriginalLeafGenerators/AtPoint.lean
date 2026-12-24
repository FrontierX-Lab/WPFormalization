import Papers.WP.Proof.Local.JointAreaSource.Budgets
import Papers.WP.Proof.Local.JointPerimeter.AtFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.LeafGenerators
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Stage1.FinitePrimitive WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry

/-- The existing genuine graph-side area estimate at an ARBITRARY actual
basepoint. SAME word cluster/support and physical lengths are preserved;
no ambient conjugation changes the original surface or its WP law. -/
theorem actual_tuple_cluster_budgets_at
    (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)){j:ℕ}(a:Fin j→PSL2)
    (D:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (p:ℍ)(R:ℝ)(hR:0≤R)(ha:∀i,dist p (a i • p)≤R)
    (s:SupportCluster B hc h (shortBasedWords a) D) :
    let Q:=clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
    let Lambda0:=2*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
    Q.piece.model.surface.area univ≤ENNReal.ofReal (2*Lambda0) ∧
      boundaryLength Q.piece.boundary≤2*Lambda0 ∧ 0<Q.piece.model.negativeEuler ∧
      2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤
        Nat.ceil (max (2*Lambda0) 0/(2*Real.pi))+2 := by
  let F:=clusterCurves B hc h (shortBasedWords a) D s.val
  have hF:F.Nonempty:=clusterCurves_nonempty B hc h (shortBasedWords a) D s.val
  let N:=catalogueNetwork B hc l F
  let :PreconnectedSpace N.support:=catalogueNetwork_preconnected B hc l F
    (clusterCurves_preconnected B hc h (shortBasedWords a) D s.val)
  let Q:=clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
  let Lambda0:=2*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hactual:=WP.V5.Stage1.JointAreaSource.actual_catalogue_area_le_twice_original_periods B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property
  have heq:=WP.V5.Stage1.JointAreaAssembly.actual_catalogue_area_eq_supportingPieceData B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property Q
  have hArea:Q.piece.model.surface.area univ≤ENNReal.ofReal (2*Lambda0) := by
    rw [heq] at hactual
    have hl:=WP.V5.JointPerimeter.tuple_cluster_length_at_le B hc h a D p R hR ha s.val
    calc
      _≤2*ENNReal.ofReal (∑gamma∈F,B.curves.length gamma):=hactual
      _≤2*ENNReal.ofReal Lambda0:=mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hl)
      _= _ :=by rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)];simp
  have hPer:=WP.V5.JointPerimeter.tuple_support_perimeter_at_le B hc h l a D p R hR ha s
  have hpos:=(WP.V5.Stage1.JointTopology.support_positive_stable_type B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s).1
  have hType:=(WP.V5.Stage1.JointTopology.support_type_bounds_from_area B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s (2*Lambda0) hArea).2.2
  refine ⟨hArea,?_,hpos,?_⟩
  · change boundaryLength Q.piece.boundary≤2*Lambda0
    convert hPer using 1
    dsimp only [Lambda0]
    ring
  · simpa only [WP.V5.Stage1.JointTopology.eulerCap] using hType

end WP.V5.Stage1.LeafGenerators
