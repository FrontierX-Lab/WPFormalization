import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedChainComparison

/-! Compatibility of the actual five-point conic model with affine base change. -/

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
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ

theorem disjoint_poles (x : Y) (hx : a ∈ (p x).asIdeal) :
    x ∈ Set.range (W false) → x ∉ Set.range (W true) := by
  rintro ⟨t, rfl⟩ ht
  change t ∈ W false ⁻¹ᵁ (W true).opensRange at ht
  rw [BaseChange.polynomialChart_range] at ht
  change t ∈ W false ⁻¹ᵁ BaseChange.chartOpen K R ρ 1 at ht
  rw [BaseChange.polynomialChart_preimage_standard] at ht
  change C a * X ^ 2 ∉ t.asIdeal at ht
  change a ∈ ((W false ≫ p) t).asIdeal at hx
  rw [BaseChange.polynomialChart_ground] at hx
  exact ht (t.asIdeal.mul_mem_right _ (show C a ∈ t.asIdeal from hx))

theorem three_opens {Z : Scheme.{0}} [Finite (IrreducibleComponent Z)]
    (D U V : Set Z) (hd : IsOpen D) (hu : IsOpen U) (hv : IsOpen V)
    (hd' : D.Nonempty) (hu' : U.Nonempty) (hv' : V.Nonempty)
    (hdu : Disjoint D U) (hdv : Disjoint D V) (huv : Disjoint U V) :
    3 ≤ Nat.card (IrreducibleComponent Z) := by
  have ex {O : Set Z} (ho : O.Nonempty) :
      ∃ A : IrreducibleComponent Z, (A.val ∩ O).Nonempty := by
    obtain ⟨x, hx⟩ := ho
    exact ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, x,
      mem_irreducibleComponent, hx⟩
  have ne {P Q : Set Z} (hp : IsOpen P) (hq : IsOpen Q) (h : Disjoint P Q)
      {A B : IrreducibleComponent Z} (ha : (A.val ∩ P).Nonempty) (hb : (B.val ∩ Q).Nonempty) :
      A ≠ B := by
    rintro rfl
    obtain ⟨z, _, hz, ht⟩ := A.property.1.2 P Q hp hq ha hb
    exact Set.disjoint_left.mp h hz ht
  obtain ⟨D', hD⟩ := ex hd'
  obtain ⟨U', hU⟩ := ex hu'
  obtain ⟨V', hV⟩ := ex hv'
  have hn : D' ∉ ({U', V'} : Set (IrreducibleComponent Z)) :=
    fun e => (Set.mem_insert_iff.mp e).elim (ne hd hu hdu hD hU) (ne hd hv hdv hD hV)
  have hl := Set.ncard_le_ncard (Set.subset_univ ({D', U', V'} : Set (IrreducibleComponent Z)))
  rw [Set.ncard_insert_of_notMem hn, Set.ncard_pair (ne hu hv huv hU hV),
    Set.ncard_univ] at hl
  exact hl

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
