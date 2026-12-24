import Papers.WP.Proof.Local.JointAreaSource.Budgets
import Papers.WP.Proof.Local.JointPerimeter.AtFrame

/-! The already proved W2 area/perimeter argument at an arbitrary actual
H2 point. The source period sum and graph-area producers are reused; no new
area or topology input, fixed-origin restriction, or scale loss is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.NativeRootBudget
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.JointAreaSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration

/-- The universal root complexity cutoff is fixed by R,j before every
ambient topology, number of cusps, source point, or cut. -/
def rootCap (R:ℝ) (j:ℕ) : ℕ:=
  Nat.ceil (max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) 0/(2*Real.pi))

theorem actual_tuple_cluster_budget_at
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)) {j:ℕ} (a:Fin j→PSL2)
    (D:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (z:ℍ) (R:ℝ) (hR:0≤R) (hshort:∀i,dist z (a i • z)≤R)
    (s:SupportCluster B hc h (shortBasedWords a) D) :
    let Q:=clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
    Q.piece.model.surface.area univ≤ENNReal.ofReal (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) ∧
      boundaryLength Q.piece.boundary≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2) ∧
      0<Q.piece.model.negativeEuler ∧
      2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤rootCap R j+2 := by
  let F:=clusterCurves B hc h (shortBasedWords a) D s.val
  have hF:F.Nonempty:=clusterCurves_nonempty B hc h (shortBasedWords a) D s.val
  have hconn:IsPreconnected (carrier B F):=clusterCurves_preconnected B hc h (shortBasedWords a) D s.val
  let N:=catalogueNetwork B hc l F
  let :PreconnectedSpace N.support:=catalogueNetwork_preconnected B hc l F hconn
  let Q:=clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
  let A:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hactual:=actual_catalogue_area_le_twice_original_periods B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property
  have heq:=JointAreaAssembly.actual_catalogue_area_eq_supportingPieceData B hc l F
    (catalogueBasepoint B F hF) (catalogueBasepoint_mem B F hF) s.property Q
  have hArea:Q.piece.model.surface.area univ≤ENNReal.ofReal A:=by
    rw [heq] at hactual
    have hl:=WP.V5.JointPerimeter.tuple_cluster_length_at_le B hc h a D z R hR hshort s.val
    calc
      _ ≤ 2*ENNReal.ofReal (∑gamma∈F,B.curves.length gamma):=hactual
      _ ≤ 2*ENNReal.ofReal (2*R*(2*(j:ℝ)+(2*(j:ℝ))^2)):=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hl)
      _ = _ := by
        rw [show A=2*(2*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) by dsimp only [A];ring,
          ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]
        norm_num
  have hp:=WP.V5.JointPerimeter.tuple_support_perimeter_at_le B hc h l a D z R hR hshort s
  have hpos:=(JointTopology.support_positive_stable_type B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s).1
  have ht:=(JointTopology.support_type_bounds_from_area B hc h (shortBasedWords a) D
    (originalSupportingPieces B hc l) s A hArea).2.2
  exact ⟨hArea,hp,hpos,ht⟩

end WP.V5.NativeRootBudget
