import Papers.WP.Proof.Local.BasedCarrier.BasedWordBudget
import Papers.WP.Proof.Critical.ShortConfigurationRecordingClusters
import Mathlib.Data.Fintype.EquivFin

/-! The true closed-word catalog split by its actual trace intersections.
This removes the false need to assume the WHOLE word graph connected. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordClusters
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W)

def catalog : Finset B.curves.Primitive := closedWordCatalog B.surface hc h B.curves W D

def catalogCurve (i : Fin (catalog B hc h W D).card) : B.curves.Primitive :=
  ((catalog B hc h W D).equivFin.symm i).val

theorem catalogCurve_injective : Function.Injective (catalogCurve B hc h W D) := by
  intro i j he
  apply (catalog B hc h W D).equivFin.symm.injective
  exact Subtype.ext he

abbrev Cluster := WP.Critical.ShortConfiguration.CurveCluster B (catalogCurve B hc h W D)

def clusterCurves (c : Cluster B hc h W D) : Finset B.curves.Primitive :=
  WP.Critical.ShortConfiguration.clusterPrimitives B (catalogCurve B hc h W D) c

theorem clusterCurves_nonempty (c : Cluster B hc h W D) :
    (clusterCurves B hc h W D c).Nonempty :=
  WP.Critical.ShortConfiguration.clusterPrimitives_nonempty B (catalogCurve B hc h W D) c

theorem clusterCurves_preconnected (c : Cluster B hc h W D) :
    IsPreconnected (carrier B (clusterCurves B hc h W D c)) :=
  WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B (catalogCurve B hc h W D) c

def Nonannular (c : Cluster B hc h W D) : Prop :=
  2 ≤ (clusterCurves B hc h W D c).card ∨
    ∃ g ∈ clusterCurves B hc h W D c, ¬SimpleTrace B g

def Annular (c : Cluster B hc h W D) : Prop :=
  ∃ g : B.curves.Primitive, clusterCurves B hc h W D c = {g} ∧ SimpleTrace B g

/-- Classification of each REAL graph component, not yet the generated
subgroup's supporting component. -/
theorem cluster_dichotomy (c : Cluster B hc h W D) :
    Nonannular B hc h W D c ∨ Annular B hc h W D c := by
  by_cases hn : 2 ≤ (clusterCurves B hc h W D c).card
  · exact Or.inl (Or.inl hn)
  have hp := (clusterCurves_nonempty B hc h W D c).card_pos
  have he : (clusterCurves B hc h W D c).card = 1 := by omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp he
  by_cases hs : SimpleTrace B g
  · exact Or.inr ⟨g, hg, hs⟩
  · exact Or.inl (Or.inr ⟨g, by rw [hg]; simp, hs⟩)

theorem cluster_dichotomy_disjoint (c : Cluster B hc h W D) :
    ¬(Nonannular B hc h W D c ∧ Annular B hc h W D c) := by
  rintro ⟨hn, g, hg, hs⟩
  rcases hn with hn | ⟨f, hf, hns⟩
  · rw [hg] at hn
    simp at hn
  · rw [hg, Finset.mem_singleton] at hf
    exact hns (hf ▸ hs)

/-- Only the existing genuine classical creator is called, separately on
each ACTUALLY connected nonannular trace cluster. -/
def clusterSupport (P : SupportingPieceClassics B hc) (c : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) : SupportingPieceData B (clusterCurves B hc h W D c) :=
  P.support _ (clusterCurves_nonempty B hc h W D c)
    (clusterCurves_preconnected B hc h W D c) hn

/-- Original graph unions are disjoint. This is deliberately NOT a claim
that their filled supporting interiors are already proved disjoint. -/
theorem cluster_graphs_disjoint (c d : Cluster B hc h W D) (hcd : c ≠ d) :
    Disjoint (carrier B (clusterCurves B hc h W D c))
      (carrier B (clusterCurves B hc h W D d)) := by
  change Disjoint (carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B (catalogCurve B hc h W D) c))
    (carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B (catalogCurve B hc h W D) d))
  rw [WP.Critical.ShortConfiguration.clusterPrimitives_carrier, WP.Critical.ShortConfiguration.clusterPrimitives_carrier]
  exact WP.FiniteIntersectionClusters.carrier_disjoint _ hcd

end WP.V5.Local.WordClusters
