import Papers.WP.Proof.External.Classical.ActualIndependentMixedPower

/-! Geometrically integral members for all mixed powers, using global
generation on one side and affine chart generation on the other. -/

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
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

/-- First find independent ratios for the positive pure power, then use
one section of the other line on a smaller affine chart. -/
theorem HasGeneratedCharts.mixed_independent (hm : HasGeneratedCharts q M)
    (hl : HasSectionCover L) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T] (hd : 1 < topologicalKrullDim T) :
    ∃ H : T.affineOpens, Nonempty H.val ∧ IndependentInverseChart (t ≫ q)
      ((Scheme.Modules.pullback t).obj (pencilInverseLine L M m 1 n)) H.val := by
  have hg := hm.on_closed_pure_power t L hn
  unfold pencilInverseLine at hg ⊢
  rw [Nat.mul_zero] at hg
  obtain ⟨B, ⟨⟨u, hu⟩⟩, hb⟩ := hg.independent hd
  obtain ⟨V, hv, hf⟩ := hl (t u)
  have he : u ∈ B.val ⊓ t ⁻¹ᵁ V := ⟨hu, hv⟩
  obtain ⟨H, ha, hh, hz⟩ := exists_isAffineOpen_mem_and_subset he
  let _ : Nonempty H := ⟨⟨u, hh⟩⟩
  have hi : IndependentInverseChart (t ≫ q)
      ((Scheme.Modules.pullback t).obj ((powerStep M (n * 1)).obj (unit W))) H :=
    hb.shrink (le_trans hz inf_le_left)
  exact ⟨⟨H, ha⟩, inferInstance, hi.iterate_pull t hf (le_trans hz inf_le_right) (n * m)⟩

variable [CharZero K] [IsAlgClosed K] [Uncountable K]

/-- The actual integral-section hypothesis for each mixed power is a
consequence of the two line-system hypotheses. -/
theorem HasGeneratedCharts.mixed_integral_sections [IsProper q]
    (hm : HasGeneratedCharts q M) (hl : HasSectionCover L) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IntegralSectionsAboveCurve (pencilInverseLine L M m 1 n) := by
  intro T t ht hi hd
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
  let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
  let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  have hf := (hl.pencil hm.cover m 1 n).pullback t
  obtain ⟨U, ⟨⟨u, hu⟩⟩, hv⟩ := hm.mixed_independent hl hn m t hd
  let _ : Nonempty U.val := ⟨⟨u, hu⟩⟩
  obtain ⟨S, hs, hc⟩ := finite_tests_for_prime_chart hf.frames U u hu
  obtain ⟨s, ha, hp⟩ := hv.avoiding U.property hf.generated (hs.insert u)
  exact ⟨s, (ha u (Set.mem_insert _ _)).ne_zero, hf.frames,
    hc s (fun x hx => ha x (Set.mem_insert_of_mem _ hx)) hp⟩

end WP.NefFoundations
