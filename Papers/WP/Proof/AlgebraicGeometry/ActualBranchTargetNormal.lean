import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTargetStalks

/-! The stable branch target is integral and every nonempty affine chart is normal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open WP.AlgebraicGeometry.UniversalSmoothing
open SepTree SepTree.AxisChart
variable {R : Type} [CommRing R] {S D : Scheme.{0}}
local notation "V" => Spec (CommRingCat.of R)

variable [IsDomain R] [Algebra ℂ R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K

omit [Algebra ℂ R] in
theorem integral_base [IsIntegral Y] {p : D ⟶ V} [Flat p] [GeometricallyReduced p]
    {u : Y ⟶ D} {q : Y ⟶ k} (h : IsPullback u q p (η)) : IsIntegral D := by
  have hd : closure (Set.range u) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap p (specializes (K := K) (p x))
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z _ hz'
    exact hz.mem_closed isClosed_closure (subset_closure ⟨y, hy⟩)
  have : IrreducibleSpace ↥D := by
    rw [irreducibleSpace_def]
    have hh := ((irreducibleSpace_def ↥Y).mp inferInstance).image u u.continuous.continuousOn
    change IsIrreducible (u '' Set.univ) at hh
    rw [Set.image_univ] at hh
    change IsIrreducible (Set.univ : Set D)
    rw [← hd]
    exact hh.closure
  have : Finite (irreducibleComponents ↥(V)) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  have : IsReduced D :=
    GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents p
  exact isIntegral_of_irreducibleSpace_of_isReduced D

theorem target_normal [IsIntegrallyClosed R] [IsIntegral D] {p : D ⟶ V}
    (h : Charts p) (U : D.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(D, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let z : Spec Γ(D, U) := ⟨P, inferInstance⟩
  have : IsIntegrallyClosed ((Spec Γ(D, U)).presheaf.stalk z) :=
    IsIntegrallyClosed.of_equiv (asIso (hU.fromSpec.stalkMap z)).commRingCatIsoToRingEquiv
      (h := target_stalks h _)
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso _ z).commRingCatIsoToRingEquiv

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents StableBranchCover

variable (R) [ValuationRing R] [IsAlgClosed K]

theorem normal_extension (B : Boundary K)
    (y : k ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ (D : StableMarkedCurveFamily (V) 0 B.size)
      (u : projectiveLine K ⟶ D.prestable.curve),
      IsPullback u (lineStructureMorphism K) D.prestable.projection (η) ∧
      IsIntegral D.prestable.curve ∧ Charts D.prestable.projection ∧
      (∀ U : D.prestable.curve.Opens, IsAffineOpen U → Nonempty U →
        IsIntegrallyClosed Γ(D.prestable.curve, U)) ∧
      ∀ i, B.marks i ≫ u = η ≫ D.prestable.marks i := by
  obtain ⟨I, hI, e, x, D, u, hu, hw, hc, h01⟩ := B.extension R y
  let T := D.stable hc h01 e
  let : Flat T.prestable.projection := T.prestable.flat
  let : GeometricallyReduced T.prestable.projection := T.prestable.reduced
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  have hp : IsPullback u (lineStructureMorphism K) T.prestable.projection (η) := hu
  have : IsIntegral T.prestable.curve := integral_base (Y := projectiveLine K) hp
  have ht : Charts T.prestable.projection := D.charts
  exact ⟨T, u, hp, this, ht, fun U hU _ => target_normal ht U hU, hw⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
