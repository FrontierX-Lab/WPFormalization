import Papers.WP.Proof.AlgebraicGeometry.FourMarkedCotangentBaseChange
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Intrinsic marked cotangents on the actual stable marked family groupoid. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}

/-- Every mark is closed in its actual proper stable family. -/
theorem stableMarked_section_isClosedImmersion (F : StableMarkedCurveFamily S g n) (j : Fin n) :
    IsClosedImmersion (F.prestable.marks j) := by
  let := F.prestable.proper
  let : IsClosedImmersion (F.prestable.marks j ≫ F.prestable.projection) := by
    rw [F.prestable.section_eq]
    infer_instance
  exact IsClosedImmersion.of_comp (F.prestable.marks j) (F.prestable.projection)

private theorem markedFamilyIso_section_square {F G : StableMarkedCurveFamily S g n}
    (e : F ⟶ G) (j : Fin n) : G.prestable.marks j ≫ e.iso.inv = 𝟙 S ≫ F.prestable.marks j :=
  (e.symm.marks j).trans (Category.id_comp _).symm

/-- An isomorphism of actual stable marked families carries the intrinsic
conormal of each specified section to the corresponding conormal. -/
def stableMarkedCotangent_iso {F G : StableMarkedCurveFamily S g n}
    (e : F ⟶ G) (j : Fin n) : markedCotangent F j ≅ markedCotangent G j := by
  letI := stableMarked_section_isClosedImmersion F j
  letI := stableMarked_section_isClosedImmersion G j
  let h := markedFamilyIso_section_square e j
  have hp : IsPullback (G.prestable.marks j) (𝟙 S) e.iso.inv (F.prestable.marks j) :=
    IsPullback.of_vert_isIso ⟨h⟩
  let map := conormalMap (F.prestable.marks j) (G.prestable.marks j) e.iso.inv (𝟙 S) h
  have hmap : IsIso map := BaseChange.openConormalMap_isIso _ _ _ _ h hp
  exact ((Scheme.Modules.pullbackId S).app (markedCotangent F j)).symm ≪≫ @asIso _ _ _ _ map hmap

/-- Compare the same marked cotangent with the intrinsic cotangent on the
literal Cartesian family, along any morphism of the underlying schemes. -/
def stableMarkedCotangent_baseChangeMap (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) (j : Fin n) :
    (Scheme.Modules.pullback f).obj (markedCotangent F j) ⟶
      markedCotangent (cartesianStableFamily F f) j :=
  conormalMap (F.prestable.marks j) ((cartesianStableFamily F f).prestable.marks j)
    (pullback.fst F.prestable.projection f) f
    (cartesianMarks_fst F.prestable.projection f F.prestable.marks F.prestable.section_eq j)

/-- The canonical comparison is invertible along an arbitrary actual open
restriction, so the global sheaf restricts to the cotangent of the restricted family. -/
theorem stableMarkedCotangent_openBaseChange_isIso (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) [IsOpenImmersion f] (j : Fin n) :
    IsIso (stableMarkedCotangent_baseChangeMap F f j) := by
  let G := cartesianStableFamily F f
  let := stableMarked_section_isClosedImmersion F j
  let := stableMarked_section_isClosedImmersion G j
  let p := F.prestable.projection
  let s := F.prestable.marks j
  let t := G.prestable.marks j
  let l : G.prestable.curve ⟶ F.prestable.curve := pullback.fst p f
  have h : t ≫ l = f ≫ s :=
    cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq j
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (pullback.fst p f))
  have hp : IsPullback t f l s := BaseChange.sectionChart_isPullback p s
    (F.prestable.section_eq j) G.prestable.projection t (G.prestable.section_eq j) f l
    (pullback.condition (f := p) (g := f)) h
  exact BaseChange.openConormalMap_isIso s t l f h hp

end WP.AlgebraicGeometry.MarkedCurves
