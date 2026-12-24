import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldCore
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldWaist
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryDefinitions

/-! The actual finite opening has a single canonical algebraic
representation on the original cofinite deck. All mixed-slice
conditions except the topological marking and exact cusp equivalence
are derived from the verified same-group geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped MatrixGroups UpperHalfPlane Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening WP.V5.DenseGeometry

/-- The reference here is the actual original old finite surface. -/
@[reducible] def openingOldReference {t : FiniteTree} (R : FiniteRealization t) : CofiniteSurfaceGroup :=
  ⟨actualGroup R.geometry.atlas R.geometry.holonomy,finite_realization_cofinite t R⟩

/-- The literal positive fold representation of the genuine old deck. -/
def openingFoldRepresentation {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) : Representation (openingOldReference R) :=
  ⟨(openingFoldSurfaceGroup R.geometry.atlas d hd).val.group.subtype.comp
    (openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd).toMonoidHom⟩

/-- No other group replaces the image of the real old marked deck. -/
theorem openingFoldRepresentation_range {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) : (openingFoldRepresentation R d hd).hom.range =
      (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let e := openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd
  ext g
  constructor
  · rintro ⟨b,rfl⟩
    exact (e b).property
  · intro hg
    obtain ⟨b,hb⟩ := e.surjective (⟨g,hg⟩ : Deck Γ)
    exact ⟨b,congrArg Subtype.val hb⟩

private theorem openingFoldRepresentation_faithful {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) : Function.Injective (openingFoldRepresentation R d hd).hom := by
  intro x y h
  exact (openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd).injective (Subtype.ext h)

private theorem openingFoldRepresentation_image {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) (ρ : Representation (openingOldReference R))
    (hρ : ρ = openingFoldRepresentation R d hd) (hD : DiscreteTopology ρ.hom.range)
    (hTF : TorsionFree ρ.hom.range) :
    representationImage (openingOldReference R) ρ hD hTF =
      openingFoldSurfaceGroup R.geometry.atlas d hd := by
  subst ρ
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply SetLike.coe_injective
  exact congrArg (fun H : Subgroup PSL2 => (H : Set PSL2))
    (openingFoldRepresentation_range R d hd)

private theorem openingFoldRepresentation_target {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) :
    (openingFoldRepresentation R d hd).hom (R.cusps.peripheral.generator 0) =
      (QuotientGroup.mk (openingMatrix d) : PSL2) := by
  simpa [openingFoldRepresentation] using actual_opening_nonorigin_labelled_generators R d hd 0

/-- Exact remaining conditions for the genuine mixed marked slice. The
original orientation-compatible topological marking and the precise
cusp classification are the two remaining statements on this fixed
actual representation. The target's length, frontier, finite core,
freeness, and closed discrete image are proved. -/
theorem openingFoldRepresentation_mixed_admissible_iff {t : FiniteTree} (R : FiniteRealization t)
    {L : ℝ} (hL : 0 < L) :
    let P := R.cusps.peripheral
    let d := openingStrength L
    let hD := (openingStrength_pos hL).le
    let ρ := openingFoldRepresentation R d hD
    let Z := oneBoundaryLengths (t.1.numLeaves+2) L
    BorderedWP.MixedAdmissible P Z ρ ↔
      HasGeometricMarking (openingOldReference R) ρ ∧
      (∀ b : Deck (openingOldReference R).val, IsParabolicPSL (ρ.hom b) ↔
        ∃ (i : Fin (t.1.numLeaves+2)) (a : Deck (openingOldReference R).val) (m : ℤ),
          Z i = 0 ∧ m ≠ 0 ∧ b = a * (P.generator i)^m * a⁻¹) := by
  dsimp only
  let d := openingStrength L
  let hd := (openingStrength_pos hL).le
  let ρ := openingFoldRepresentation R d hd
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let Z := oneBoundaryLengths (t.1.numLeaves+2) L
  have hRange : ρ.hom.range = Γ.val.group := openingFoldRepresentation_range R d hd
  have hD : DiscreteTopology ρ.hom.range := by rw [hRange]; exact Γ.property.1
  have hTF : TorsionFree ρ.hom.range := by rw [hRange]; exact Γ.property.2
  have hCore := actual_opening_fold_finite_regular_core R d hd
  have hT : ρ.hom (R.cusps.peripheral.generator 0) =
      (QuotientGroup.mk (openingMatrix d) : PSL2) := openingFoldRepresentation_target R d hd
  have hZ (i : Fin (t.1.numLeaves+2)) (hi : 0 < Z i) : i = 0 := by
    by_contra hz
    have he : i.val ≠ 0 := fun h => hz (Fin.ext h)
    simp [Z,oneBoundaryLengths,he] at hi
  constructor
  · intro h
    exact ⟨h.marking,h.cusps⟩
  · rintro ⟨hMark,hCusps⟩
    refine
      { nonnegative := ?_
        faithful := openingFoldRepresentation_faithful R d hd
        discrete := hD
        torsionFree := hTF
        marking := hMark
        cusps := hCusps
        boundary_axial := ?_
        boundary_length := ?_
        boundary_frontier := ?_
        core_interior_nonempty := ?_
        core_finite := ?_ }
    · intro i
      unfold oneBoundaryLengths
      split_ifs <;> linarith
    · intro i hi
      obtain rfl := hZ i hi
      rw [hT]
      exact (isAxial_mk_iff _).mpr (openingMatrix_hyperbolic (openingStrength_pos hL))
    · intro i hi
      obtain rfl := hZ i hi
      rw [hT]
      exact openingMatrix_translationLength hL
    · intro i hi
      obtain rfl := hZ i hi
      rw [hT,hRange]
      exact actual_opened_target_axis_on_convex_core_frontier R.geometry.atlas (openingStrength_pos hL)
    · rw [hRange]
      exact hCore.1
    · rw [openingFoldRepresentation_image R d hd ρ rfl hD hTF]
      exact hCore.2.2.1

end WP.V5.Brownian.BC.OpeningHead
