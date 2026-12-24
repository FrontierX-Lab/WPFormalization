import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStableRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOrderedPrestable

/-! Actual stable parameter schemes through all stable marked complex curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PencilLift


open StableMarkedFamilyOver PrestableLog

variable {g n : ℕ}
local notation "U" => Spec (CommRingCat.of ℂ)
local notation "Y" => StableMarkedFamilyOver U g n

abbrev pointedMap (m g n : ℕ) := (pointedOpen m g n).ι ≫ orderedMap m g n

instance pointed_noetherian (m g n : ℕ) : IsLocallyNoetherian (pointedOpen m g n).toScheme :=
  isLocallyNoetherian_of_isOpenImmersion (pointedOpen m g n).ι

def models (hr : 2 < 2 * g + n) (m : ℕ) : Y :=
  stablePart (Pointed.prestable m g n) (pointedMap m g n) hr

instance model_type (hr : 2 < 2 * g + n) (m : ℕ) :
    LocallyOfFiniteType (models hr m).ground := by
  let _ := ordered_type m g n
  change LocallyOfFiniteType
    ((locus (Pointed.prestable m g n) (pointedMap m g n) hr).ι ≫
      (pointedOpen m g n).ι ≫ orderedMap m g n)
  infer_instance

instance model_lfp (hr : 2 < 2 * g + n) (m : ℕ) :
    LocallyOfFinitePresentation (models hr m).ground := by
  infer_instance

theorem model_span (hr : 2 < 2 * g + n) (D : StableMarkedCurveFamily U g n) :
    ∃ m : ℕ, Nonempty (MarkedChartSpan (𝟙 U) (models hr m).ground D (models hr m).family U) := by
  obtain ⟨m,b,v,hb,hv,hm⟩ := exists_prestableFibre D hr
  obtain ⟨t,a,ht,ha,hs⟩ :=
    lift_stable (Pointed.prestable m g n) (pointedMap m g n) hr D b v hv hm
  refine ⟨m, ⟨⟨D.prestable.curve, D.prestable.projection, 𝟙 _, t, ?_, 𝟙 _, a,
    IsPullback.of_horiz_isIso ⟨by simp⟩, ha, D.prestable.marks, D.prestable.section_eq,
    fun i => by simp, hs⟩⟩⟩
  change 𝟙 U ≫ 𝟙 U = t ≫ (locus (Pointed.prestable m g n) (pointedMap m g n) hr).ι ≫
    pointedMap m g n
  rw [Category.id_comp, ← Category.assoc, ht]
  exact hb.symm

theorem models_cover (hr : 2 < 2 * g + n) : CoversComplexCurves (models hr) := by
  intro D
  obtain ⟨m, e⟩ := model_span hr D
  exact ⟨m, U, e, ⟨IsLocalRing.closedPoint ℂ⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
