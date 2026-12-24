import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Stalk

/-! One exclusive affine chart for each of finitely many disjoint principal sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {r : ℕ}
  (s : Fin r → (Spec (CommRingCat.of R) ⟶ X)) [∀ i, IsClosedImmersion (s i)]

/-- The actual open away from the union of the prescribed pole sections. -/
def actualExclusivePoleComplement : X.Opens :=
  ⟨(⋃ i, Set.range (s i))ᶜ, (isClosed_iUnion_of_finite
    fun i => (s i).isClosedEmbedding.isClosed_range).isOpen_compl⟩

private abbrev B := actualExclusivePoleComplement s

private theorem basic_of_equation (i : Fin r) (U : X.affineOpens) (t : Γ(X, U.val))
    (hI : (s i).ker.ideal U = Ideal.span {t})
    (hoff : ∀ j, j ≠ i → Disjoint (U.val : Set X) (Set.range (s j))) :
    X.basicOpen t = U.val ⊓ B s := by
  have hi := (s i).ker.coe_support_inter U
  rw [hI, X.zeroLocus_span, X.zeroLocus_singleton, Scheme.Hom.support_ker,
    (s i).isClosedEmbedding.isClosed_range.closure_eq] at hi
  apply Opens.ext
  ext x
  constructor
  · intro hx
    have hxU := X.basicOpen_le t hx
    refine ⟨hxU, ?_⟩
    intro hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    by_cases h : j = i
    · subst j
      exact ((hi ▸ (show x ∈ Set.range (s i) ∩ U.val from ⟨hj, hxU⟩)).1) hx
    · exact Set.disjoint_left.mp (hoff j h) hxU hj
  · rintro ⟨hxU, hxB⟩
    by_contra hx
    have hm : x ∈ Set.range (s i) ∩ U.val :=
      hi.symm ▸ (show x ∈ (↑(X.basicOpen t) : Set X)ᶜ ∩ U.val from ⟨hx, hxU⟩)
    exact hxB (Set.mem_iUnion.mpr ⟨i, hm.1⟩)

variable [IsLocalRing R]
  (hdis : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
  (hgen : ∀ i, ∃ (A : X.affineOpens) (t : Γ(X, A.val)),
    s i (IsLocalRing.closedPoint R) ∈ A.val ∧ (s i).ker.ideal A = Ideal.span {t})

include hdis hgen

private theorem oneChart (i : Fin r) :
    ∃ (U : X.affineOpens) (t : Γ(X, U.val)), Set.range (s i) ⊆ (U.val : Set X) ∧
      (s i).ker.ideal U = Ideal.span {t} ∧ X.basicOpen t = U.val ⊓ B s ∧
      ∀ j, j ≠ i → Disjoint (U.val : Set X) (Set.range (s j)) := by
  obtain ⟨A, a, ha, hI⟩ := hgen i
  let Z := ⋃ j : {j // j ≠ i}, Set.range (s j.val)
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun j =>
    (s j.val).isClosedEmbedding.isClosed_range
  let C : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hx : s i (IsLocalRing.closedPoint R) ∈ A.val ⊓ C := by
    refine ⟨ha, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (hdis j.property) hj (Set.mem_range_self _)
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset hx
  let U : X.affineOpens := ⟨W, hW⟩
  have hWA : U ≤ A := fun _ h => (hw h).1
  let t := X.presheaf.map (homOfLE (show W ≤ A.val from hWA)).op a
  have h₁ : (s i).ker.ideal U = Ideal.span {t} := by
    have e := (s i).ker.map_ideal (U := U) (V := A) hWA
    rw [hI, Ideal.map_span, Set.image_singleton] at e
    exact e.symm
  have h₂ (j) (hji : j ≠ i) : Disjoint (U.val : Set X) (Set.range (s j)) :=
    Set.disjoint_left.mpr fun x hxU hj => (hw hxU).2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  refine ⟨U, t, ?_, h₁, basic_of_equation s i U t h₁ h₂, h₂⟩
  rintro _ ⟨x, rfl⟩
  change x ∈ s i ⁻¹ᵁ W
  rw [Scheme.preimage_eq_top_of_closedPoint_mem (s i) hxW]
  trivial

set_option maxHeartbeats 1350000 in
-- Enumerate a subcover without repeating one of the chosen pole charts.
/-- All unequal chart pairs intersect inside the true complement. A chart with
no pole uses equation one, and each other equation generates the original section ideal. -/
theorem exists_actualExclusivePrincipalPoleCover [CompactSpace X] :
    ∃ (m : ℕ) (U : Fin m → X.Opens) (t : ∀ i, Γ(X, U i)) (hAff : ∀ i, IsAffineOpen (U i)),
      iSup U = ⊤ ∧ (∀ i j, i ≠ j → U i ⊓ U j ≤ B s) ∧
      (∀ i, X.basicOpen (t i) = U i ⊓ B s) ∧
      ∀ i, t i = 1 ∨ ∃ k, (s k).ker.ideal ⟨U i, hAff i⟩ = Ideal.span {t i} := by
  classical
  choose A a ha hI hbasic hdisj using oneChart s hdis hgen
  let L := {V : X.affineOpens // V.val ≤ B s}
  let J := Fin r ⊕ L
  let V : J → X.affineOpens
    | .inl k => A k
    | .inr v => v.val
  let z : ∀ j : J, Γ(X, (V j).val)
    | .inl k => a k
    | .inr _ => 1
  have hrow (j : J) : X.basicOpen (z j) = (V j).val ⊓ B s ∧
      (z j = 1 ∨ ∃ k, (s k).ker.ideal (V j) = Ideal.span {z j}) := by
    cases j with
    | inl k => exact ⟨hbasic k, Or.inr ⟨k, hI k⟩⟩
    | inr v =>
      exact ⟨(X.basicOpen_one (U := v.val.val)).trans (inf_eq_left.mpr v.property).symm,
        Or.inl rfl⟩
  have hcov : (Set.univ : Set X) ⊆ ⋃ j : J, ((V j).val : Set X) := by
    intro x _
    by_cases hx : x ∈ B s
    · obtain ⟨W, hW, hxW, hWB⟩ := exists_isAffineOpen_mem_and_subset hx
      exact Set.mem_iUnion.mpr ⟨.inr ⟨⟨W, hW⟩, hWB⟩, hxW⟩
    · have hx' : x ∈ ⋃ k, Set.range (s k) := not_not.mp hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx'
      exact Set.mem_iUnion.mpr ⟨.inl k, ha k hk⟩
  have tag (j : J) {x : X} {k : Fin r} (hx : x ∈ (V j).val) (hk : x ∈ Set.range (s k)) :
      j = Sum.inl k := by
    cases j with
    | inl l =>
      by_cases h : k = l
      · exact congrArg Sum.inl h.symm
      · exact (Set.disjoint_left.mp (hdisj l k h) hx hk).elim
    | inr v => exact (v.property hx (Set.mem_iUnion.mpr ⟨k, hk⟩)).elim
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun j : J => ((V j).val : Set X)) (fun j => (V j).val.isOpen) hcov
  let e := (Fintype.equivFin ↥T).symm
  refine ⟨_, fun i => (V (e i).val).val, fun i => z (e i).val,
    fun i => (V (e i).val).property, ?_, ?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨e.symm ⟨j, hj⟩, by simpa using hx⟩
  · intro i j hij x hx hm
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
    exact hij (e.injective (Subtype.ext
      ((tag (e i).val hx.1 hk).trans (tag (e j).val hx.2 hk).symm)))
  · exact fun i => (hrow (e i).val).1
  · exact fun i => (hrow (e i).val).2

end WP.AlgebraicGeometry.MarkedCurves
