import Papers.WP.Proof.AlgebraicGeometry.ActualConicClosedRestriction

/-! The corrected local maps glue on the total space of a marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeAlgebra
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {R : Type} [CommRing R]
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "X" => (Polynomial.X : P)

open ProjectiveSmoothingSections
local notation "C" => Polynomial.C
local notation "X₀" => (Polynomial.X : Polynomial ℂ)
variable {S : Type} [CommRing S]

variable {A B D H : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing H]
  [Algebra A B] [Algebra A D] [Algebra A H]
local notation "ι" => algebraMap A B
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

variable {e t : A} {x y : B} {D' H' : Type} [CommRing D'] [CommRing H']
  [Algebra A D'] [Algebra A H']
local notation "δ" => ι e
local notation "κ'" => algebraMap A D'
local notation "η'" => algebraMap A H'

local notation "SA" => Spec (CommRingCat.of A)
local notation "SB" => Spec (CommRingCat.of B)
local notation "SD" => Spec (CommRingCat.of D)
local notation "SD'" => Spec (CommRingCat.of D')

/-- Glue the corrected chart maps to a single map on the original family. It
respects all four sections and restricts to the input maps on each closed chart. -/
theorem lift_to_total {Y : Scheme.{0}} (g : Y ⟶ SA) (marks : Fin 4 → (SA ⟶ Y))
    (a : SB ⟶ Y) (b : SD ⟶ Y) (c : SD' ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    (hc : ∀ m : Y, m ∈ Set.range a ∨ m ∈ Set.range b ∨ m ∈ Set.range c)
    (hd : Set.range b ∩ Set.range c ⊆ Set.range a)
    (ha : a ≫ g = Spec.algebraMap A B) (hb : b ≫ g = Spec.algebraMap A D)
    (hc' : c ≫ g = Spec.algebraMap A D')
    (σ : ℂ →+* A)
    (he : e * e = 0) (ht : e * t = 0)
    (i : B →ₐ[A] H) (j : D →ₐ[A] H) (k : B →ₐ[A] H') (l : D' →ₐ[A] H')
    (s : B →ₐ[A] A) (v : D →ₐ[A] A) (s' : B →ₐ[A] A) (v' : D' →ₐ[A] A)
    (hij : IsPullback (test i) (test j) a b) (hkl : IsPullback (test k) (test l) a c)
    (h₀ : test v ≫ b = marks 0) (h₁' : test v' ≫ c = marks 1)
    (h₂' : test s' ≫ a = marks 2) (h₃ : test s ≫ a = marks 3)
    (p : D) (q : D')
    (hg : Generates A δ x y) (h : δ ∣ x * y - ι t)
    (hg₁ : Generates A (η e) (i x) (j p)) (h₁ : η e ∣ i x * j p - 1)
    (hg₂ : Generates A (η' e) (k y) (l q)) (h₂ : η' e ∣ k y * l q - 1)
    (hs : e ∣ s x - 1) (hv : e ∣ v p) (hs' : e ∣ s' y - 1) (hv' : e ∣ v' q) :
    ∃ (r : A) (f : Y ⟶ totalScheme ℂ), e ∣ r - t ∧
      f ≫ Q = g ≫ parameterPoint σ r ∧
      (∀ m, marks m ≫ f = parameterPoint σ r ≫ fourSections ℂ m) ∧
      cut δ ≫ a ≫ f = cut δ ≫ centerMap σ x y ∧
      cut (κ e) ≫ b ≫ f = cut (κ e) ≫ infinityMap σ false t p ∧
      cut (κ' e) ≫ c ≫ f = cut (κ' e) ≫ infinityMap σ true t q := by
  obtain ⟨r, u, w, d, d', hr, hu, hw, hd₀, hd₁, hu₀, hu₁, hu₂, huv, huw, h₄, h₅, h₆, h₇⟩ :=
    lift_on_charts σ he ht i j k l s v s' v' p q hg h hg₁ h₁ hg₂ h₂ hs hv hs' hv'
  obtain ⟨f, hfa, hfb, hfc⟩ := glue_three a b c hc hd hij hkl _ _ _ huv huw
  refine ⟨r, f, hr, ?_, ?_, ?_, ?_, ?_⟩
  · apply ext_three a b c hc
    · rw [← Category.assoc, ← Category.assoc, hfa, ha, hu₀]
    · rw [← Category.assoc, ← Category.assoc, hfb, hb, hu₁]
    rw [← Category.assoc, ← Category.assoc, hfc, hc', hu₂]
  · intro m
    fin_cases m
    · change marks 0 ≫ f = parameterPoint σ r ≫ fourSections ℂ 0
      rw [← h₀, Category.assoc, hfb, h₄]
    · change marks 1 ≫ f = parameterPoint σ r ≫ fourSections ℂ 1
      rw [← h₁', Category.assoc, hfc, h₅]
    · change marks 2 ≫ f = parameterPoint σ r ≫ fourSections ℂ 2
      rw [← h₂', Category.assoc, hfa, h₆]
    change marks 3 ≫ f = parameterPoint σ r ≫ fourSections ℂ 3
    rw [← h₃, Category.assoc, hfa, h₇]
  · rw [hfa]
    exact center_reduction σ hu hw
  · rw [hfb]
    exact outer_reduction σ false hr hd₀
  rw [hfc]
  exact outer_reduction σ true hr hd₁

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
