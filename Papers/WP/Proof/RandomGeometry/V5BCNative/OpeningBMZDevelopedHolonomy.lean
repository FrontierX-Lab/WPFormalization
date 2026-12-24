import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveGeometricMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningCommonDevelopedAtlas
import Papers.WP.Proof.Geometry.CuspOpeningBMZRibFrame

/-! The genuine BMZ leaf side pairings, expressed in the common angular
development, generate the literal naturally marked positive fold. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common SideDevelopment
open WP.V5.CuspOpening

/-- The physical affine BMZ target pairing, taken in the inverse
orientation and in the real three-endpoint root coordinates of (O.3).
Non-target degree-one cusps retain the normalized translation. -/
def bmzDegreeOneDevelopedLeafPairing {t : FiniteTree}
    (A : Vertex (.inl t) → PSL2) {L : ℝ} (hL : 0 < L) (v : OpeningFoldIndex t) : PSL2 :=
  if v.val = rootVertex _ then
    let q := Real.exp (L/2)
    let hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
    A v.val * QuotientGroup.mk
      (bmzRibFrame q hq * (bmzRibGenerator q hq)⁻¹ * (bmzRibFrame q hq)⁻¹) *
        (A v.val)⁻¹
  else A v.val * leafTranslation * (A v.val)⁻¹

/-- The same developed leaf pairings comprise the free fold
representation, up to the single positive BMZ root frame. All
individual inner transitions use the original old angular labels. -/
theorem bmz_degree_one_leaf_pairing_eq_actual_opening (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) → PSL2)
    (hA : ∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
      A w = A v * developingStep j k
        (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k))
    {L : ℝ} (hL : 0 < L) (v : OpeningFoldIndex t.val) :
    bmzDegreeOneDevelopedLeafPairing A hL v =
      A (rootVertex _) * openingFoldGenerator R.geometry.atlas (openingStrength L) v *
        (A (rootVertex _))⁻¹ := by
  unfold bmzDegreeOneDevelopedLeafPairing openingFoldGenerator
  by_cases hv : v.val = rootVertex _
  · simp only [hv,ite_true]
    have hPair := bmz_rib_generator_opening_physical_length hL
    dsimp only at hPair
    rw [hPair]
  · simp only [ite_eq_right hv]
    rw [match_original_inner_development_of_bmz_steps t R A hA v.val,foldGenerator]
    group

/-- Positive BMZ holonomy, in the actual common angular atlas, is the
conjugate of the marked positive fold holonomy. This includes the
target physical rib gluing at its original fixed length. -/
theorem bmz_degree_one_glued_holonomy_eq_actual_opening
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (A : Vertex (.inl t.val) → PSL2)
    (hA : ∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
      A w = A v * developingStep j k
        (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k))
    {L : ℝ} (hL : 0 < L) :
    Subgroup.closure (range (bmzDegreeOneDevelopedLeafPairing A hL)) =
      (openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le).val.group.map
        (MulAut.conj (A (rootVertex _))).toMonoidHom := by
  let C := (MulAut.conj (A (rootVertex _))).toMonoidHom
  let d := openingStrength L
  have hΦ : FreeGroup.lift (bmzDegreeOneDevelopedLeafPairing A hL) =
      C.comp (openingFoldHom R.geometry.atlas d) := by
    apply FreeGroup.ext_hom
    intro v
    rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,openingFoldHom,FreeGroup.lift_apply_of]
    exact bmz_degree_one_leaf_pairing_eq_actual_opening t R A hA hL v
  rw [←FreeGroup.range_lift_eq_closure,hΦ,MonoidHom.range_comp]
  rfl

/-- The true mixed marked image has the same literal surface group,
not merely conjugacy or the same geometric signature. -/
theorem actual_positive_opening_marked_image_eq
    (hClassical : ClassicalOrientedFiniteEndsMarking)
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {L : ℝ} (hL : 0 < L) :
    BorderedWP.markedImage (actualPositiveOpeningMarkedRepresentation hClassical t R hL) =
      openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply SetLike.coe_injective
  exact congrArg (fun H : Subgroup PSL2 => (H : Set PSL2))
    (openingFoldRepresentation_range R (openingStrength L) (openingStrength_pos hL).le)

end WP.V5.Brownian.BC.OpeningHead
