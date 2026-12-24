import Papers.WP.Proof.AlgebraicGeometry.ActualConicCoordinateComparison

/-! Coordinate lifting on a specified three-open cover of a four-pointed family. -/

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

/-- The corrected maps have equal composites on the two central intersections
and give the four original sections of the conic on the nose. -/
theorem lift_on_charts (σ : ℂ →+* A)
    (he : e * e = 0) (ht : e * t = 0)
    (i : B →ₐ[A] H) (j : D →ₐ[A] H) (k : B →ₐ[A] H') (l : D' →ₐ[A] H')
    (s : B →ₐ[A] A) (v : D →ₐ[A] A) (s' : B →ₐ[A] A) (v' : D' →ₐ[A] A)
    (p : D) (q : D')
    (hg : Generates A δ x y) (h : δ ∣ x * y - ι t)
    (hg₁ : Generates A (η e) (i x) (j p)) (h₁ : η e ∣ i x * j p - 1)
    (hg₂ : Generates A (η' e) (k y) (l q)) (h₂ : η' e ∣ k y * l q - 1)
    (hs : e ∣ s x - 1) (hv : e ∣ v p) (hs' : e ∣ s' y - 1) (hv' : e ∣ v' q) :
    ∃ (r : A) (u w : B) (a : D) (b : D'),
      e ∣ r - t ∧ δ ∣ u - x ∧ δ ∣ w - y ∧ κ e ∣ a - p ∧ κ' e ∣ b - q ∧
        centerMap σ u w ≫ Q = Spec.algebraMap A B ≫ parameterPoint σ r ∧
        infinityMap σ false r a ≫ Q = Spec.algebraMap A D ≫ parameterPoint σ r ∧
        infinityMap σ true r b ≫ Q = Spec.algebraMap A D' ≫ parameterPoint σ r ∧
        test i ≫ centerMap σ u w = test j ≫ infinityMap σ false r a ∧
        test k ≫ centerMap σ u w = test l ≫ infinityMap σ true r b ∧
        test v ≫ infinityMap σ false r a = parameterPoint σ r ≫ fourSections ℂ 0 ∧
        test v' ≫ infinityMap σ true r b = parameterPoint σ r ≫ fourSections ℂ 1 ∧
        test s' ≫ centerMap σ u w = parameterPoint σ r ≫ fourSections ℂ 2 ∧
        test s ≫ centerMap σ u w = parameterPoint σ r ≫ fourSections ℂ 3 := by
  obtain ⟨r, u, w, a, b, hr, hu, hw, ha, hb, _, h₀, hi, hk, hv₀, hv₁, h₂, h₂', h₃, h₃'⟩ :=
    lift_marked_coordinates he ht i j k l s v s' v' p q hg h hg₁ h₁ hg₂ h₂ hs hv hs' hv'
  exact ⟨r, u, w, a, b, hr, hu, hw, ha, hb, center_over σ h₀, outer_over σ _ _ _,
    outer_over σ _ _ _, (charts_agree_iff σ i j false a h₀).mpr hi,
    (charts_agree_iff σ k l true b h₀).mpr hk, (infinity_agree_iff σ false v r a).mpr hv₀,
    (infinity_agree_iff σ true v' r b).mpr hv₁,
    (moving_agree_iff σ false s' r u w).mpr ⟨h₂, h₂'⟩,
    (moving_agree_iff σ true s r u w).mpr ⟨h₃, h₃'⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
