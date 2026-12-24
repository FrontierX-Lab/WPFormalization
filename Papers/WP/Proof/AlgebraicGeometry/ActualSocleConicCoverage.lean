import Papers.WP.Proof.AlgebraicGeometry.ActualSocleChartEquations

/-! Affine chart coordinates and equations of the original closed conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveZeroFiber
open WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveSmoothingSections
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

variable {X X₀ T S : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "SC" => Spec (CommRingCat.of (closed e))
local notation "SCB" => Spec (CommRingCat.of (closed δ))
local notation "SD" => Spec (CommRingCat.of D)

variable (σ : ℂ →+* A) {t : A}

variable {k : X₀ ⟶ X} {f : X₀ ⟶ totalScheme ℂ}
local notation "allC" => totalScheme ℂ

theorem cover_total (z : allC) :
    z ∈ (Z).opensRange ∨ z ∈ (W false).opensRange ∨ z ∈ (W true).opensRange := by
  rw [familyZEmbedding_range, familyInfinityEmbedding_range, familyInfinityEmbedding_range]
  have h : z ∈ ⨆ i, standardChart ℂ i := by rw [standardCharts_cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  fin_cases i
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)
  exact Or.inl hi

theorem overlap_total : (W false).opensRange ⊓ (W true).opensRange ≤ (Z).opensRange := by
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  change y ∈ W false ⁻¹ᵁ (W true).opensRange at hy
  change y ∈ W false ⁻¹ᵁ (Z).opensRange
  rw [familyZEmbedding_range]
  rw [familyInfinityEmbedding_range] at hy
  change y ∈ W false ⁻¹ᵁ standardChart ℂ 1 at hy
  change y ∈ W false ⁻¹ᵁ standardChart ℂ 2
  rw [infinityEmbedding_preimage_chart] at hy ⊢
  change y ∈ PrimeSpectrum.basicOpen (Polynomial.C Polynomial.X * (Polynomial.X : P) ^ 2) at hy
  rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_pow _ _ (by decide)] at hy
  exact hy.2

omit [Algebra A B] in
theorem onCut_range {s : SA ⟶ X} {z : SA ⟶ allC} (hs : e * e = 0)
    (h : OnCut e k f s z) {a : SB ⟶ X} [IsOpenImmersion a]
    {u : L ⟶ allC} [IsOpenImmersion u]
    (ha : k ⁻¹ᵁ a.opensRange = f ⁻¹ᵁ u.opensRange)
    (hu : Set.range z ⊆ Set.range u) : Set.range s ⊆ Set.range a := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, rfl⟩ := onto_cut hs x
  obtain ⟨v, hv, hw⟩ := h
  have hm : v p ∈ f ⁻¹ᵁ u.opensRange := by
    apply hu
    exact ⟨cut e p, congrArg (fun w => w p) hw⟩
  rw [← ha] at hm
  have he : s (cut e p) = k (v p) := congrArg (fun w => w p) hv
  rw [he]
  exact hm

theorem moving_range (b : Bool) :
    Set.range (parameterPoint σ t ≫ movingSection ℂ b) ⊆ Set.range (Z) := by
  rw [parameterPoint, moving_value, node]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

theorem infinity_range (b : Bool) :
    Set.range (parameterPoint σ t ≫ infinitySection ℂ b) ⊆ Set.range (W b) := by
  rw [parameterPoint, infinity_value, infinity]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

theorem lifted_cover [Surjective k] {a b c : X.Opens}
    (ha : k ⁻¹ᵁ a = f ⁻¹ᵁ (Z).opensRange)
    (hb : k ⁻¹ᵁ b = f ⁻¹ᵁ (W false).opensRange)
    (hc : k ⁻¹ᵁ c = f ⁻¹ᵁ (W true).opensRange) :
    (∀ p : X, p ∈ a ∨ p ∈ b ∨ p ∈ c) ∧ (b ⊓ c ≤ a) := by
  constructor
  · intro p
    obtain ⟨x, rfl⟩ := k.surjective p
    change x ∈ k ⁻¹ᵁ a ∨ x ∈ k ⁻¹ᵁ b ∨ x ∈ k ⁻¹ᵁ c
    rw [ha, hb, hc]
    exact cover_total (f x)
  intro p
  obtain ⟨x, rfl⟩ := k.surjective p
  change x ∈ k ⁻¹ᵁ (b ⊓ c) → x ∈ k ⁻¹ᵁ a
  rw [k.preimage_inf, ha, hb, hc]
  exact fun h => overlap_total h

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
