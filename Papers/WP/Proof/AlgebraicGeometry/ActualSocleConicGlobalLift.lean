import Papers.WP.Proof.AlgebraicGeometry.ActualSocleConicChartAssembly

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

set_option maxHeartbeats 3500000 in
-- Compare the three affine charts and their reductions on the original nonreduced family.
theorem lift_conic [IsLocalRing A] (he : e ≠ 0) (hs : e * e = 0)
    (hm : ∀ u ∈ IsLocalRing.maximalIdeal A, u * e = 0) (ht : e * t = 0)
    (g : X ⟶ SA) [IsSeparated g] [Flat g] [LocallyOfFiniteType g]
    (marks : Fin 4 → (SA ⟶ X)) (hmarks : ∀ i, marks i ≫ g = 𝟙 _)
    {r : X₀ ⟶ SC} (hk : IsPullback k r g (cut e))
    (hf : IsPullback f r Q (cut e ≫ parameterPoint σ t))
    (hz : ∀ i, OnCut e k f (marks i) (parameterPoint σ t ≫ fourSections ℂ i)) :
    ∃ (r : A) (w : X ⟶ allC), e ∣ r - t ∧
      w ≫ Q = g ≫ parameterPoint σ r ∧
      (∀ m, marks m ≫ w = parameterPoint σ r ≫ fourSections ℂ m) ∧ k ≫ w = f := by
  let : IsClosedImmersion k := MorphismProperty.of_isPullback hk.flip (cut_closed e)
  let : Surjective k :=
    MorphismProperty.of_isPullback hk.flip (show Surjective (cut e) from ⟨onto_cut hs⟩)
  obtain ⟨B, _, _, a, _, ha, ra⟩ := chart_lift he hs hm hk (chart_preimage_affine hf (Z))
  obtain ⟨D, _, _, b, _, hb, rb⟩ := chart_lift he hs hm hk (chart_preimage_affine hf (W false))
  obtain ⟨D', _, _, c, _, hc, rc⟩ := chart_lift he hs hm hk (chart_preimage_affine hf (W true))
  obtain ⟨a₀, _, u, h₁, r₁, e₁, p₁⟩ := chart_reduction hk ha hf (Z) ra
  obtain ⟨b₀, _, v, h₂, r₂, e₂, p₂⟩ := chart_reduction hk hb hf (W false) rb
  obtain ⟨c₀, _, v', h₃, r₃, e₃, p₃⟩ := chart_reduction hk hc hf (W true) rc
  obtain ⟨x, y, hg, hxy, hu⟩ := center_coordinates σ u p₁
  obtain ⟨p, hp, hv⟩ := infinity_coordinates σ false v p₂
  obtain ⟨q, hq, hv'⟩ := infinity_coordinates σ true v' p₃
  obtain ⟨s, w, hs', hw, hm', hx, hy, hz'⟩ :=
    lift_from_coordinates σ g marks hmarks hs ht hz a b c ha hb hc ra rb rc p q hg hxy hp hq
      ⟨a₀, h₁, (e₁.trans hu).symm⟩ ⟨b₀, h₂, (e₂.trans hv).symm⟩
      ⟨c₀, h₃, (e₃.trans hv').symm⟩
  refine ⟨s, w, hs', hw, hm', ?_⟩
  have cov (z : X₀) : z ∈ a₀.opensRange ∨ z ∈ b₀.opensRange ∨ z ∈ c₀.opensRange := by
    rw [r₁, r₂, r₃]
    exact cover_total (f z)
  apply ext_three a₀ b₀ c₀ cov
  · rw [← Category.assoc, ← h₁, Category.assoc, hx, e₁, hu]
  · rw [← Category.assoc, ← h₂, Category.assoc, hy, e₂, hv]
  rw [← Category.assoc, ← h₃, Category.assoc, hz', e₃, hv']

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
