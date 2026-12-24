import Papers.WP.Proof.AlgebraicGeometry.ActualSocleConicCoverage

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

variable {D' : Type} [CommRing D'] [Algebra A D']
local notation "κ'" => algebraMap A D'
local notation "SD'" => Spec (CommRingCat.of D')

set_option maxHeartbeats 2600000 in
-- Simultaneously construct two affine intersections, four lifted sections, and all chart maps.
theorem lift_from_coordinates [Mono k] [Surjective k]
    (g : X ⟶ SA) [IsSeparated g] (marks : Fin 4 → (SA ⟶ X))
    (hm : ∀ i, marks i ≫ g = 𝟙 _) (hs : e * e = 0) (ht : e * t = 0)
    (hz : ∀ i, OnCut e k f (marks i) (parameterPoint σ t ≫ fourSections ℂ i))
    (a : SB ⟶ X) (b : SD ⟶ X) (c : SD' ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    (ha : a ≫ g = Spec.algebraMap A B) (hb : b ≫ g = Spec.algebraMap A D)
    (hc : c ≫ g = Spec.algebraMap A D')
    (ra : k ⁻¹ᵁ a.opensRange = f ⁻¹ᵁ (Z).opensRange)
    (rb : k ⁻¹ᵁ b.opensRange = f ⁻¹ᵁ (W false).opensRange)
    (rc : k ⁻¹ᵁ c.opensRange = f ⁻¹ᵁ (W true).opensRange)
    (p : D) (q : D') (hg : Generates A δ x y) (hxy : δ ∣ x * y - ι t)
    (hp : Generates A (κ e) (κ t) p) (hq : Generates A (κ' e) (κ' t) q)
    (hₐ : OnCut e k f a (centerMap σ x y)) (hₚ : OnCut e k f b (infinityMap σ false t p))
    (hₛ : OnCut e k f c (infinityMap σ true t q)) :
    ∃ (r : A) (w : X ⟶ allC), e ∣ r - t ∧
      w ≫ Q = g ≫ parameterPoint σ r ∧
      (∀ m, marks m ≫ w = parameterPoint σ r ≫ fourSections ℂ m) ∧
      cut δ ≫ a ≫ w = cut δ ≫ centerMap σ x y ∧
      cut (κ e) ≫ b ≫ w = cut (κ e) ≫ infinityMap σ false t p ∧
      cut (κ' e) ≫ c ≫ w = cut (κ' e) ≫ infinityMap σ true t q := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from g]; infer_instance⟩
  obtain ⟨cov, sub⟩ := lifted_cover ra rb rc
  obtain ⟨H, _, _, i, j, hij⟩ := overlap_algebra a b ha hb
  obtain ⟨H', _, _, l, m, hlm⟩ := overlap_algebra a c ha hc
  obtain ⟨s, h₃⟩ := section_algebra a ha (marks 3) (hm 3)
    (onCut_range hs (hz 3) ra (moving_range σ (t := t) true))
  obtain ⟨s', h₂⟩ := section_algebra a ha (marks 2) (hm 2)
    (onCut_range hs (hz 2) ra (moving_range σ (t := t) false))
  obtain ⟨v, h₀⟩ := section_algebra b hb (marks 0) (hm 0)
    (onCut_range hs (hz 0) rb (infinity_range σ (t := t) false))
  obtain ⟨v', h₁⟩ := section_algebra c hc (marks 1) (hm 1)
    (onCut_range hs (hz 1) rc (infinity_range σ (t := t) true))
  have hw := overlap_equation σ i j false hₐ hₚ hij.w hxy
  have hw' := overlap_equation σ l m true hₐ hₛ hlm.w hxy
  refine lift_to_total g marks a b c cov sub ha hb hc σ hs ht i j l m s v s' v'
    hij hlm h₀ h₁ h₂ h₃ p q hg hxy
    (overlap_generates i j hij false hg hp hxy hw) hw
    (overlap_generates l m hlm true hg hq hxy hw') hw' ?_ ?_ ?_ ?_
  · exact moving_equation σ (t := t) s true hₐ (by rw [h₃]; exact hz 3)
  · exact infinity_equation σ v false hₚ (by rw [h₀]; exact hz 0)
  · exact moving_equation σ (t := t) s' false hₐ (by rw [h₂]; exact hz 2)
  exact infinity_equation σ v' true hₛ (by rw [h₁]; exact hz 1)

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
