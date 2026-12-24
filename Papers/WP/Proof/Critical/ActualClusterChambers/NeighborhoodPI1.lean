import Papers.WP.Proof.External.ShortRegularNeighborhoodGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW
import Papers.WP.Proof.Topology.FiniteGraphFundamentalGroup

noncomputable section
universe u v
namespace WP.V5.Stage1.ActiveChambers
open Set WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,v} X)
  (D : NeighborhoodData N)

/-- Actual inclusion of the graph carrier into its own regular neighborhood. -/
def neighborhoodInclusion : C(N.support, D.region) :=
  setInclusion (D.support_interior.trans interior_subset)

/-- The given relative deformation proves the true retraction identity on
the whole original graph, rather than assuming another homotopy-inverse field. -/
theorem neighborhood_retract_inclusion (p : N.support) :
    D.retract (neighborhoodInclusion N D p) = p := by
  obtain ⟨H⟩ := D.deformation
  apply Subtype.ext
  exact (congrArg Subtype.val (H.fst_eq_snd p.property)).symm

/-- The graph induces a SURJECTION on pi1 of its actual unfilled regular
neighborhood, with the same actual basepoint and inclusion. This statement
does not identify that neighborhood with a filled hyperbolic support. -/
theorem neighborhoodInclusion_pi1_surjective (p : N.support) :
    Function.Surjective (FundamentalGroup.map (neighborhoodInclusion N D) p) := by
  let i := neighborhoodInclusion N D
  obtain ⟨H⟩ := D.deformation
  intro c
  induction c using Quotient.ind with
  | _ q =>
    let qR : Path p p := {
      toFun := fun t => D.retract (q t)
      continuous_toFun := D.retract.continuous.comp q.continuous
      source' := by rw [q.source]; exact neighborhood_retract_inclusion N D p
      target' := by rw [q.target]; exact neighborhood_retract_inclusion N D p }
    have hq : q.Homotopic (qR.map i.continuous) := by
      refine ⟨{
        toHomotopy := {
          toFun := fun ts => H (ts.1, q ts.2)
          continuous_toFun := H.continuous.comp
            (continuous_fst.prodMk (q.continuous.comp continuous_snd))
          map_zero_left := fun t => H.apply_zero (q t)
          map_one_left := fun t => H.apply_one (q t) }
        prop' := ?_ }⟩
      intro t s hs
      change H (t, q s) = q s
      rcases hs with hs | hs
      · subst s
        rw [q.source]
        exact H.prop t (i p) p.property
      · rw [Set.mem_singleton_iff] at hs
        subst s
        rw [q.target]
        exact H.prop t (i p) p.property
    refine ⟨FundamentalGroup.fromPath ⟦qR⟧, ?_⟩
    exact Quotient.sound hq.symm

/-- Actual bounded generation of pi1 of the SAME unfilled regular neighborhood.
The generators are true loop classes, not a scalar rank or a supplied budget. -/
theorem neighborhood_generators (M : EmbeddedNetwork.{u,0} X) (E : NeighborhoodData M)
    [PreconnectedSpace M.support] (p : M.support) :
    ∃ s : Finset (FundamentalGroup E.region (neighborhoodInclusion M E p)),
      Subgroup.closure (s : Set (FundamentalGroup E.region (neighborhoodInclusion M E p))) = ⊤ ∧
      s.card ≤ Nat.card M.Edge := by
  classical
  obtain ⟨s, hs, hcard⟩ := WP.Topology.FiniteGraphPI1.classics.generators M.support (networkCW M)
    (networkCW_finite M) (fun n hn => networkCW_high_cells_empty M n hn) inferInstance p
  let f := FundamentalGroup.map (neighborhoodInclusion M E) p
  refine ⟨s.image f, ?_, (Finset.card_image_le).trans (hcard.trans_eq (networkCW_one_cells_card M))⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs,
    Subgroup.map_top_of_surjective f (neighborhoodInclusion_pi1_surjective M E p)]

end WP.V5.Stage1.ActiveChambers
