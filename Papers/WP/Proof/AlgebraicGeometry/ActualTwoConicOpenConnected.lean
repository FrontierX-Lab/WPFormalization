import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductNodal

/-! Partial contraction of a conic smoothing onto the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

theorem open_complement_connected {D U V : Scheme.{0}} [PreconnectedSpace D]
    [IrreducibleSpace V] (i : U ⟶ D) (j : V ⟶ D) [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) : PreconnectedSpace U := by
  apply preconnectedSpace_iff_univ.mpr
  intro s t hs ht hst h₁ h₂
  obtain ⟨x, _, hx⟩ := h₁
  obtain ⟨y, _, hy⟩ := h₂
  let S := i '' s
  let U' := i '' t
  let V' := Set.range j
  have hS : IsOpen S := i.isOpenEmbedding.isOpenMap _ hs
  have hU : IsOpen U' := i.isOpenEmbedding.isOpenMap _ ht
  have hV : IsOpen V' := j.isOpenEmbedding.isOpen_range
  have hX : Set.univ ⊆ S ∪ (U' ∪ V') := by
    intro z _
    rcases hc z with ⟨w, rfl⟩ | h
    · rcases hst (Set.mem_univ w) with hw | hw
      · exact Or.inl ⟨w, hw, rfl⟩
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    exact Or.inr (Or.inr h)
  have hY : Set.univ ⊆ U' ∪ (S ∪ V') := by
    rw [Set.union_left_comm U' S]
    exact hX
  suffices h : (S ∩ U').Nonempty by
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := h
    exact ⟨z, trivial, hz, i.isOpenEmbedding.injective he ▸ hw⟩
  obtain ⟨d, _, hd, hd'⟩ := isPreconnected_univ _ _ hS (hU.union hV) hX
    ⟨i x, trivial, x, hx, rfl⟩ ⟨i y, trivial, Or.inl ⟨y, hy, rfl⟩⟩
  rcases hd' with hd' | ⟨r, rfl⟩
  · exact ⟨d, hd, hd'⟩
  obtain ⟨e, _, he, he'⟩ := isPreconnected_univ _ _ hU (hS.union hV) hY
    ⟨i y, trivial, y, hy, rfl⟩ ⟨i x, trivial, Or.inl ⟨x, hx, rfl⟩⟩
  rcases he' with he' | ⟨w, rfl⟩
  · exact ⟨e, he', he⟩
  obtain ⟨z, _, hz, hz'⟩ := PreirreducibleSpace.isPreirreducible_univ _ _
    (hS.preimage j.continuous) (hU.preimage j.continuous) ⟨r, trivial, hd⟩ ⟨w, trivial, he⟩
  exact ⟨j z, hz, hz'⟩

theorem affine_irreducible (i : Bool) :
    GeometricallyIrreducible (W i ≫ p) := by
  rw [BaseChange.polynomialChart_ground]
  constructor
  refine (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := fun x : Scheme.{0} => IrreducibleSpace ↥x)).mpr ?_
  intro M _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let : Algebra R M := φ.hom.toAlgebra
  let d := NonzeroProjectiveLine.genericPolynomialFibreIso R M
  exact d.inv.homeomorph.surjective.irreducibleSpace d.inv.continuous

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
