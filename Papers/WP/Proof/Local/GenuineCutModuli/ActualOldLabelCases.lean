import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPCutCuspRealization

/-! An original end is a numbered retained edge or a specific surviving parent cusp. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.Critical.ShortConfiguration

open RefinedComponent
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

open private old_label_of_length_reindex from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds
theorem original_complement_label_cases (i : Fin (n - k)) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    (∃ j : Fin k, Fin.castLE (by omega : k ≤ n-k) j = i) ∨
      ∃ j : {j : Fin n // (T.cut o.val).cuspVertex j = c},
        (Fintype.equivFin ((T.cut o.val).Boundary c)).symm
          (pantsStarActualComplementLabels T o hn i) = Sum.inl j := by
  intro c
  let W := pantsStarRelativeComplementLabels T o hn c rfl
  let e := Fintype.equivFin ((T.cut o.val).Boundary c)
  cases h : e.symm (W i) with
  | inl j => exact Or.inr ⟨j,h⟩
  | inr y =>
    left
    refine ⟨y.val.1,W.injective ?_⟩
    have hw := old_label_of_length_reindex _ c _ W
      (pantsStarRelativeComplementLabels_lengths T o hn c rfl) y
    exact hw.trans ((congrArg e h.symm).trans (e.apply_symm_apply _))

end WP.V5.Stage1.LiteralCutTransplant
