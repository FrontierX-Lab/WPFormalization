import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction

/-! Passage from affine test families to arbitrary scheme tests for an étale atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type} {T S : Scheme.{0}} (Y : ι → M g n)
    (q : T ⟶ U) (G : StableMarkedCurveFamily T g n)

private def affineSpectra (B : Scheme.{0}) : B.OpenCover :=
  Scheme.Cover.mkOfCovers B.affineOpens (fun i => Spec Γ(B, i.val))
    (fun i => stableAffineOpenBase i) (by
      intro x
      obtain ⟨i, z, hz⟩ := B.directedAffineCover.exists_eq x
      refine ⟨i, ?_⟩
      change x ∈ Set.range i.property.fromSpec
      rw [i.property.range_fromSpec, ← hz]
      exact z.property) (fun i => (inferInstance : IsOpenImmersion (stableAffineOpenBase i)))

set_option maxHeartbeats 1200000 in
-- Verify étaleness using the actual pullback squares, then lift points through the same squares.
/-- Checking the atlas on the restrictions of an individual test to affine
opens suffices, with no finiteness condition on that test. -/
theorem atlasAt_of_affine [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (hr : 2 < 2 * g + n)
    (h : ∀ i : T.affineOpens, AtlasAt Y (stableAffineOpenBase i ≫ q)
      (cartesianStableFamily G (stableAffineOpenBase i))) :
    AtlasAt Y q G := by
  choose W hw using fun i => exists_actualStableChartPullback_finitePresentation
    q (Y i).ground G (Y i).family hr
  let e (i : ι) := (hw i).1.some
  let C (i : ι) := MarkedChartSpan.represented (e i)
  have hc (i : ι) : (C i).Universal := MarkedChartSpan.represented_universal (e i)
  refine ⟨fun i => (W i).left, C, hc, ?_, ?_⟩
  · intro i
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (affineSpectra T)).mpr
    intro j
    change Etale (pullback.snd (C i).left (stableAffineOpenBase j))
    obtain ⟨_, B, hb, he, _⟩ := h j
    obtain ⟨_, H⟩ := (C i).universal_pullback_left _ (B i) (hc i) (hb i)
    rw [← H.isoPullback_inv_snd]
    have := he i
    infer_instance
  intro x
  obtain ⟨j, y, rfl⟩ := (affineSpectra T).exists_eq x
  obtain ⟨_, B, hb, _, hv⟩ := h j
  obtain ⟨i, z, hz⟩ := hv y
  obtain ⟨f, H⟩ := (C i).universal_pullback_left _ (B i) (hc i) (hb i)
  refine ⟨i, f z, ?_⟩
  rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply, hz]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
