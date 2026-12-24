import Papers.WP.Proof.Local.BasedCarrier.PrimitiveWordRoots
import Papers.WP.Proof.External.ShortSupportingPieceGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The actual finite closed-geodesic catalog of a finite based-word family,
on the SAME original source surface. Root choices are explicit data whose
ordinary existence is proved; no admitted choice occurs in a definition.
The resulting trace union is independent of every such choice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical
namespace WP.V5.Local.BasedCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

def axialWords (W : Finset PSL2) : Finset PSL2 := W.filter IsAxial

abbrev WordRootFamily (Gamma : SurfaceGroup) (W : Finset PSL2) :=
  (w : axialWords W) → WordRootData Gamma w.val

theorem exists_wordRootFamily (Gamma : SurfaceGroup) (W : Finset PSL2)
    (hW : ∀ w ∈ W, w ∈ Gamma.val.group) : Nonempty (WordRootFamily Gamma W) := by
  have h (w : axialWords W) : Nonempty (WordRootData Gamma w.val) :=
    exists_wordRootData Gamma w.val (hW w.val (Finset.mem_filter.mp w.property).1)
      (Finset.mem_filter.mp w.property).2
  exact ⟨fun w => Classical.choice (h w)⟩

/-- Literal physical trace of an axial word, defined without any root choice. -/
def closedWordTrace (S : QuotientSurface.{u}) (w : PSL2) : Set S.Point :=
  S.project '' axisSet w

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)
  (C : PrimitiveGeometry.{u,v} S) (W : Finset PSL2) (D : WordRootFamily (sourceGroup S h) W)

def closedWordClass (w : axialWords W) : C.Primitive :=
  C.classOf (axisToSource S hc h (D w).root)

def closedWordCatalog : Finset C.Primitive :=
  Finset.univ.image (closedWordClass S hc h C W D)

theorem closedWordClass_length (w : axialWords W) :
    C.length (closedWordClass S hc h C W D w) = (D w).root.period :=
  C.period_class (axisToSource S hc h (D w).root)

theorem closedWordClass_length_le_displacement (w : axialWords W) (z : ℍ) :
    C.length (closedWordClass S hc h C W D w) ≤ dist z (w.val • z) := by
  rw [closedWordClass_length]
  exact (D w).period_le_word_displacement z

theorem closedWordClass_trace (w : axialWords W) :
    C.trace (closedWordClass S hc h C W D w) = closedWordTrace S w.val := by
  have he := C.trace_class (axisToSource S hc h (D w).root)
  change C.trace (closedWordClass S hc h C W D w) = S.project '' range (D w).root.axis at he
  rw [he, closedWordTrace, (D w).axisSet_eq]

/-- The actual graph supplied to the supporting-piece creator is exactly the
union of the geodesic images of the true axial words. -/
theorem closedWordCatalog_trace :
    (⋃ c ∈ closedWordCatalog S hc h C W D, C.trace c) =
      ⋃ w : axialWords W, closedWordTrace S w.val := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc', hp⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc'
    exact ⟨w, (closedWordClass_trace S hc h C W D w) ▸ hp⟩
  · rintro ⟨w, hp⟩
    exact ⟨closedWordClass S hc h C W D w,
      Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩,
      (closedWordClass_trace S hc h C W D w).symm ▸ hp⟩

theorem closedWordCatalog_trace_independent (E : WordRootFamily (sourceGroup S h) W) :
    (⋃ c ∈ closedWordCatalog S hc h C W D, C.trace c) =
      (⋃ c ∈ closedWordCatalog S hc h C W E, C.trace c) := by
  rw [closedWordCatalog_trace, closedWordCatalog_trace]

/-- Deduplicating primitive classes cannot increase the total physical length. -/
theorem closedWordCatalog_total_length_le (z : ℍ) :
    (∑ c ∈ closedWordCatalog S hc h C W D, C.length c) ≤
      ∑ w ∈ W, dist z (w • z) := by
  have hnonneg : ∀ c ∈ (Finset.univ.image (closedWordClass S hc h C W D)), 0 ≤ C.length c :=
    fun c _ => (C.representative c).period_pos.le
  calc
    _ ≤ ∑ w : axialWords W, C.length (closedWordClass S hc h C W D w) :=
      Finset.sum_image_le_of_nonneg hnonneg
    _ ≤ ∑ w : axialWords W, dist z (w.val • z) :=
      Finset.sum_le_sum fun w _ => closedWordClass_length_le_displacement S hc h C W D w z
    _ = ∑ w ∈ axialWords W, dist z (w • z) := by
      exact Finset.sum_attach (axialWords W) (fun w => dist z (w • z))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => dist_nonneg)

end WP.V5.Local.BasedCarrier
