import Papers.WP.Proof.External.Classical.ActualSchematicDensityByDenominators

/-! A single prime chart and saturation in the other charts detect integrality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}

variable (i : T ⟶ W) [IsClosedImmersion i]

/-- Cancellation modulo the closed ideal gives regularity after restriction to the cut. -/
theorem regular_on_cut_of_cancel (B : W.affineOpens) (r : Γ(W, B.val))
    (h : ∀ a : Γ(W, B.val), a * r ∈ i.ker.ideal B → a ∈ i.ker.ideal B) :
    i.app B.val r ∈ nonZeroDivisors Γ(T, i ⁻¹ᵁ B.val) := by
  rw [← nonZeroDivisorsRight_eq_nonZeroDivisors]
  intro z hz
  obtain ⟨a, rfl⟩ := i.app_surjective B.val B.property z
  rw [Scheme.Hom.ker_apply] at h
  apply h a
  change i.app B.val (a * r) = 0
  rw [map_mul]
  exact hz

/-- For every point it is enough to find just one local denominator mapping
back into the prime chart. All denominators are tested in ambient affine rings. -/
theorem integral_of_prime_chart [AlgebraicGeometry.IsNoetherian T] (U : W.affineOpens)
    (hp : (i.ker.ideal U).IsPrime)
    (hd : ∀ x : W, ∃ (B : W.affineOpens) (r : Γ(W, B.val)), x ∈ B.val ∧
      W.basicOpen r ≤ U.val ∧ ∀ a : Γ(W, B.val), a * r ∈ i.ker.ideal B → a ∈ i.ker.ideal B) :
    IsIntegral T := by
  classical
  let V := i ⁻¹ᵁ U.val
  let _ : IsIntegral V.toScheme := integral_open_of_prime i U hp
  choose B r hx hv hr using hd
  let D (x : W) : T.affineOpens := ⟨i ⁻¹ᵁ (B x).val, (B x).property.preimage i⟩
  have hD : (⨆ x, (D x).val) = ⊤ := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨i y, hx (i y)⟩
  let _ : IsSchemeTheoreticallyDominant V.ι := by
    apply schematic_density_of_regular_cover V D hD
    intro x
    refine ⟨i.app (B x).val (r x), regular_on_cut_of_cancel i (B x) (r x) (hr x), ?_⟩
    rw [← i.preimage_basicOpen]
    exact i.preimage_mono (hv x)
  exact integral_of_schematic_dominance V.ι

end WP.NefFoundations
