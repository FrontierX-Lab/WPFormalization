import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackIsomorphism
import Mathlib.LinearAlgebra.StdBasis

/-! The same closed conic embedding pulls the actual plane O(1) back to the actual conic O(1). -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveConicO1
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped WP.Geometry.ProjectiveSmoothing

variable (K : Type) [CommRing K]

abbrev planeTransitions := positiveUnit (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
  (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))

abbrev conicTransitions := positiveUnit (ProjectiveSmoothing.grading K)
  (ProjectiveSmoothing.variableClass K) (ProjectiveSmoothing.variableClass_degree_one K)

/-- The actual quotient projection supplies the ordinary transition compatibility. -/
theorem embedding_transitionCompatible :
    ThreeChartLineSheaf.TransitionCompatible (embedding K) (planeChart K)
      (planeTransitions K) (conicTransitions K) := by
  intro i j
  have e := congrArg Units.val (embedding_positiveUnit K i j)
  change (embedding K).appLE (planeChart K i ⊓ planeChart K j)
    (embedding K ⁻¹ᵁ (planeChart K i ⊓ planeChart K j)) le_rfl _ = _ at e
  simpa only [Scheme.Hom.appLE_eq_app] using e

/-- A genuine global coefficient map, before applying the pullback adjunction. -/
def o1Pushforward : planeO1 K ⟶ (Scheme.Modules.pushforward (embedding K)).obj (conicO1 K) :=
  ThreeChartLineSheaf.coefficientPushforward (embedding K) (planeChart K)
    (planeTransitions K) (conicTransitions K) (embedding_transitionCompatible K)

/-- The single global comparison, adjoint to the actual coefficient map. -/
def o1PullbackComparison : (Scheme.Modules.pullback (embedding K)).obj (planeO1 K) ⟶ conicO1 K :=
  ThreeChartLineSheaf.pullbackComparison (embedding K) (planeChart K)
    (planeTransitions K) (conicTransitions K) (embedding_transitionCompatible K)

/-- Its restrictions are the independently constructed chart pullback isomorphisms. -/
theorem o1PullbackComparison_restrict (i : Fin 3) :
    (ThreeChartLineSheaf.restrictPullbackIso (embedding K) (planeChart K i)).inv.app (planeO1 K) ≫
      (Scheme.Modules.restrictFunctor (ProjectiveSmoothing.standardChart K i).ι).map
        (o1PullbackComparison K) = (chartModulePullbackIso K i).hom :=
  ThreeChartLineSheaf.pullbackComparison_restrict (embedding K) (planeChart K)
    (planeTransitions K) (conicTransitions K) (embedding_transitionCompatible K)
    (positiveUnit_cocycle _ _ _) (positiveUnit_cocycle _ _ _) i

/-- The global comparison is an isomorphism on the original scheme, over any commutative ring. -/
theorem o1PullbackComparison_isIso : IsIso (o1PullbackComparison K) :=
  ThreeChartLineSheaf.pullbackComparison_isIso (embedding K) (planeChart K)
    (planeTransitions K) (conicTransitions K) (embedding_transitionCompatible K)
    (positiveUnit_cocycle _ _ _) (positiveUnit_cocycle _ _ _)
    (ProjectiveSmoothing.standardCharts_cover K)

/-- The actual specified positive line sheaves, with no replacement of either object. -/
def o1PullbackIso : (Scheme.Modules.pullback (embedding K)).obj (planeO1 K) ≅ conicO1 K := by
  have := o1PullbackComparison_isIso K
  exact asIso (o1PullbackComparison K)

@[simp] theorem o1PullbackIso_hom : (o1PullbackIso K).hom = o1PullbackComparison K := rfl

@[simp] theorem o1PullbackComparison_adjunction :
    (Scheme.Modules.pullbackPushforwardAdjunction (embedding K)).homEquiv _ _
      (o1PullbackComparison K) = o1Pushforward K :=
  ThreeChartLineSheaf.pullbackComparison_adjunction _ _ _ _ _

/-- Each original homogeneous coordinate section is carried to the original conic section. -/
theorem o1Pushforward_coordinate (k : Fin 3) :
    ((o1Pushforward K).app ⊤) (planeCoordinate K k) = conicCoordinate K k := by
  apply Subtype.ext
  funext i
  change (embedding K).app (⊤ ⊓ planeChart K i)
      (ratioOn (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
        (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))
        (⊤ ⊓ planeChart K i) i k inf_le_right) =
    ratioOn (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
      (ProjectiveSmoothing.variableClass_degree_one K)
      (⊤ ⊓ ProjectiveSmoothing.standardChart K i) i k inf_le_right
  have e := embedding_ratioOn K (⊤ ⊓ planeChart K i)
    (⊤ ⊓ ProjectiveSmoothing.standardChart K i) le_rfl i k inf_le_right
  change (embedding K).appLE (⊤ ⊓ planeChart K i)
    (embedding K ⁻¹ᵁ (⊤ ⊓ planeChart K i)) le_rfl _ = _ at e
  simpa only [Scheme.Hom.appLE_eq_app] using e

/-- The original finite free coordinate module is the source of the three specified sections. -/
theorem coordinateModule_finite_free :
    Module.Finite (ProjectiveSmoothing.Base K) (Fin 3 → ProjectiveSmoothing.Base K) ∧
      Module.Free (ProjectiveSmoothing.Base K) (Fin 3 → ProjectiveSmoothing.Base K) :=
  ⟨Module.Finite.of_basis (Pi.basisFun (ProjectiveSmoothing.Base K) (Fin 3)),
    Module.Free.of_basis (Pi.basisFun (ProjectiveSmoothing.Base K) (Fin 3))⟩

/-- The concrete relative very-ample data: this closed embedding over this base, its specified
positive O(1) pullback, and the same three coordinate generators on its actual chart cover. -/
theorem relativeVeryAmple_witness :
    IsClosedImmersion (embedding K) ∧
      embedding K ≫ planeToSpecBase K = ProjectiveSmoothing.structureMorphism K ∧
      Nonempty ((Scheme.Modules.pullback (embedding K)).obj (planeO1 K) ≅ conicO1 K) ∧
      (∀ k : Fin 3, ((o1Pushforward K).app ⊤) (planeCoordinate K k) = conicCoordinate K k) ∧
      (∀ (i : Fin 3) (W : (conic K).Opens), W ≤ ProjectiveSmoothing.standardChart K i →
        ∀ a : Γ(conicO1 K, W), ∃ r : Γ(conic K, W),
          a = r • ThreeChartLineSheaf.restrict _ _ _ le_top (conicCoordinate K i)) :=
  ⟨embedding_isClosedImmersion K, embedding_base K, ⟨o1PullbackIso K⟩,
    o1Pushforward_coordinate K, conicCoordinate_generates K⟩

end WP.Geometry.ProjectiveConicO1
