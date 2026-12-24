import Papers.WP.Proof.Topology.StandardOrientableModel

/-! Geometric polygon-genus is specified by actual boundary-preserving homeomorphisms. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.StandardOrientable

/-- Ordinary geometric data: one homeomorphism carrying the same specified boundary subset. -/
structure PairModel (X : Type) [TopologicalSpace X] (B : Set X) (p b : ℕ) where
  homeomorph : X ≃ₜ model p b
  mem_boundary_iff : ∀ x : X, x ∈ B ↔ homeomorph x ∈ boundary p b

/-- This version exposes the ordinary two homeomorphisms and both boundary equalities directly. -/
theorem boundary_preserving_homeomorphs_unique {X : Type} [TopologicalSpace X] {B : Set X}
    {p b q c : ℕ} (e : X ≃ₜ model p b) (f : X ≃ₜ model q c)
    (he : ∀ x : X, x ∈ B ↔ e x ∈ boundary p b)
    (hf : ∀ x : X, x ∈ B ↔ f x ∈ boundary q c) : p = q ∧ b = c := by
  have hb : Nat.card (ConnectedComponents B) = b := by
    calc
      Nat.card (ConnectedComponents B) = Nat.card (ConnectedComponents (boundary p b)) :=
        Nat.card_congr (componentsEquiv (e.subtype he))
      _ = b := boundary_components_card p b
  have hc : Nat.card (ConnectedComponents B) = c := by
    calc
      Nat.card (ConnectedComponents B) = Nat.card (ConnectedComponents (boundary q c)) :=
        Nat.card_congr (componentsEquiv (f.subtype hf))
      _ = c := boundary_components_card q c
  have ep := (singularEuler_homeomorph e).trans (model_singular_euler p b)
  have eq := (singularEuler_homeomorph f).trans (model_singular_euler q c)
  constructor <;> omega

namespace PairModel

variable {X : Type} [TopologicalSpace X] {B : Set X} {p b : ℕ}

/-- An actual sphere homeomorphism and empty boundary give the unified sphere representation. -/
def ofSphere (e : X ≃ₜ LeanEval.Topology.ClassificationOfSurfaces.SphereRepresentative)
    (hB : B = ∅) : PairModel X B 0 0 where
  homeomorph := e.trans sphereModelHomeomorph.symm
  mem_boundary_iff := by
    intro x
    simp only [hB, boundary, Set.mem_empty_iff_false]

/-- The original commutator-pairing quotient and free sides give a unified representation. -/
def ofOrientable (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : X ≃ₜ Quot (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel p b))
    (he : ∀ x : X, x ∈ B ↔ e x ∈ CanonicalOrientableBoundary.freeSideSet p b) :
    PairModel X B p b where
  homeomorph := e.trans (orientableModelHomeomorph p b hvalid).symm
  mem_boundary_iff := by
    intro x
    change x ∈ B ↔ (orientableModelHomeomorph p b hvalid).symm (e x) ∈ boundary p b
    rw [orientableModel_boundary p b hvalid, Homeomorph.apply_symm_apply]
    exact he x

/-- Restrict the given homeomorphism to the very same specified boundary subsets. -/
def boundaryHomeomorph (E : PairModel X B p b) : B ≃ₜ boundary p b :=
  E.homeomorph.subtype E.mem_boundary_iff

/-- This is an equivalence of genuine connected components, induced by the restricted map. -/
def boundaryComponentsEquiv (E : PairModel X B p b) :
    ConnectedComponents B ≃ ConnectedComponents (boundary p b) :=
  componentsEquiv E.boundaryHomeomorph

/-- The specified boundary of any geometric representation has the stated number of components. -/
theorem boundary_components_card (E : PairModel X B p b) :
    Nat.card (ConnectedComponents B) = b := by
  calc
    Nat.card (ConnectedComponents B) =
        Nat.card (ConnectedComponents (boundary p b)) :=
      Nat.card_congr E.boundaryComponentsEquiv
    _ = b := StandardOrientable.boundary_components_card p b

/-- All actual rational singular homology groups of the represented space are finite. -/
theorem homology_finite (E : PairModel X B p b) (n : ℕ) :
    Module.Finite ℚ (RationalHomology.group X n) := by
  have := model_homology_finite p b n
  exact (RationalHomology.homotopyEquivIso E.homeomorph.toHomotopyEquiv n).toLinearEquiv.symm
    |>.finiteDimensional

/-- This transports the genuine integer singular Euler expression along the given homeomorphism. -/
theorem singular_euler (E : PairModel X B p b) :
    singularEuler X = (2 : ℤ) - 2 * (p : ℤ) - (b : ℤ) :=
  (singularEuler_homeomorph E.homeomorph).trans (model_singular_euler p b)

end PairModel

/-- Two standard representations of the same space and the same boundary force both indices. -/
theorem parameters_unique {X : Type} [TopologicalSpace X] {B : Set X}
    {p b q c : ℕ} (E : PairModel X B p b) (F : PairModel X B q c) :
    p = q ∧ b = c := by
  have hb : b = c := E.boundary_components_card.symm.trans F.boundary_components_card
  have hp := E.singular_euler
  have hq := F.singular_euler
  constructor
  · omega
  · exact hb

/-- The identity is a geometric standard representation, with its original boundary. -/
def identityPairModel (p b : ℕ) : PairModel (model p b) (boundary p b) p b where
  homeomorph := Homeomorph.refl _
  mem_boundary_iff := fun _ => Iff.rfl

/-- No alternate standard indices can be reached by a boundary-preserving homeomorphism. -/
theorem model_parameters_unique {p b q c : ℕ} (e : model p b ≃ₜ model q c)
    (he : ∀ x : model p b, x ∈ boundary p b ↔ e x ∈ boundary q c) :
    p = q ∧ b = c :=
  parameters_unique (identityPairModel p b) ⟨e, he⟩

/-- Usual polygon-genus is the index in an actual standard boundary-pair representation.
It is not defined by cell counts, a homology rank, or an Euler formula. -/
def HasPolygonGenus (X : Type) [TopologicalSpace X] (B : Set X) (p : ℕ) : Prop :=
  ∃ b : ℕ, Nonempty (PairModel X B p b)

/-- Existence of a representation is a geometric input; its genus index is unique. -/
theorem polygon_genus_unique {X : Type} [TopologicalSpace X] {B : Set X} {p q : ℕ}
    (hp : HasPolygonGenus X B p) (hq : HasPolygonGenus X B q) : p = q := by
  obtain ⟨b, ⟨E⟩⟩ := hp
  obtain ⟨c, ⟨F⟩⟩ := hq
  exact (parameters_unique E F).1

/-- Every literal standard geometric pair has its original polygon-genus. -/
theorem standard_has_polygon_genus (p b : ℕ) :
    HasPolygonGenus (model p b) (boundary p b) p :=
  ⟨b, ⟨identityPairModel p b⟩⟩

/-- This characterizes the usual polygon index by geometry, not by an arithmetic definition. -/
theorem standard_polygon_genus_iff (p b q : ℕ) :
    HasPolygonGenus (model p b) (boundary p b) q ↔ q = p := by
  constructor
  · intro h
    exact polygon_genus_unique h (standard_has_polygon_genus p b)
  · rintro rfl
    exact standard_has_polygon_genus _ b

/-- Whenever a geometric standard pair exists, the full ordered pair of indices is unique. -/
theorem existsUnique_parameters {X : Type} [TopologicalSpace X] {B : Set X}
    (h : ∃ p b : ℕ, Nonempty (PairModel X B p b)) :
    ∃! i : ℕ × ℕ, Nonempty (PairModel X B i.1 i.2) := by
  obtain ⟨p, b, ⟨E⟩⟩ := h
  refine ⟨⟨p, b⟩, ⟨E⟩, ?_⟩
  rintro ⟨q, c⟩ ⟨F⟩
  exact Prod.ext (parameters_unique F E).1 (parameters_unique F E).2

/-- The Euler formula is a consequence of geometric polygon-genus on the same boundary subset. -/
theorem polygon_genus_euler {X : Type} [TopologicalSpace X] {B : Set X} {p : ℕ}
    (h : HasPolygonGenus X B p) :
    singularEuler X = (2 : ℤ) - 2 * (p : ℤ) - (Nat.card (ConnectedComponents B) : ℤ) := by
  obtain ⟨b, ⟨E⟩⟩ := h
  rw [E.boundary_components_card]
  exact E.singular_euler

end WP.Topology.StandardOrientable
