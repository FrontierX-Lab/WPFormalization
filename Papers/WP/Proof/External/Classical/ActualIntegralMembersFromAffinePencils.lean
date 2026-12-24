import Papers.WP.Proof.External.Classical.ActualAffinePrimeDirections

/-! Recover the global integral members from prime principal equations on one affine chart. -/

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

variable {L M : W.Modules} [Infinite K]

/-- Only one nonempty affine chart on each integral subscheme is needed.
The test on the chart refers to functions, principal ideals and ground scalars. -/
def HasAffinePrimeCuts (q : W ⟶ Spec (CommRingCat.of K)) (L : W.Modules) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T],
    1 < topologicalKrullDim T →
      ∃ (U : T.affineOpens) (e : ((Scheme.Modules.pullback t).obj L).over U.val ≅
          (unit T).over U.val), Nonempty U.val ∧
        AffinePrimeDirections (affineGroundConstants (t ≫ q) U.val).hom
          (Set.range (inverseChartRatio e))

/-- Construct the integral zero scheme, including its behavior beyond
the affine test chart, by finite avoidance on the original system. -/
theorem HasAffinePrimeCuts.integral_sections [IsProper q] (h : HasAffinePrimeCuts q L)
    (hl : HasSectionCover L) : IntegralSectionsAboveCurve L := by
  intro T t ht hi hd
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
  let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
  let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  have hf := hl.pullback t
  obtain ⟨U, e, ⟨⟨u, hu⟩⟩, hv⟩ := h t hd
  obtain ⟨S, hs, hc⟩ := finite_tests_for_prime_chart hf.frames U u hu
  obtain ⟨s, ha, hp⟩ := hv.avoiding e hf.generated (hs.insert u)
  exact ⟨s, (ha u (Set.mem_insert _ _)).ne_zero, hf.frames,
    hc s (fun x hx => ha x (Set.mem_insert_of_mem _ hx)) hp⟩

variable {J : CartierPairing A q} {x y : A} {I : A →ₗ[ℝ] ℝ} {r : ℝ}

/-- A local ring-theoretic prime-direction test for the two ambient
pencils supplies the entire geometrically normalized mixed flag. -/
theorem PencilFlagAt.of_affine_prime_cuts [IsProper q] [IsIntegral W]
    (C : InverseLineClasses J) (hl : HasSectionCover L) (hm : HasGeneratedCharts q M)
    (hL : C.classOf L = x) (hM : C.classOf M = y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d) {m k n : ℕ}
    (hk : 1 ≤ k) (hd : k < d) (hn : 0 < n)
    (hz : I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0)
    (sl : HasAffinePrimeCuts q (pencilInverseLine L M m 1 n))
    (sm : HasAffinePrimeCuts q (pencilInverseLine L M 0 1 n)) :
    PencilFlagAt q L M m 1 0 1 d k :=
  .of_integral_sections C hl hm hL hM hr hr' hW hk hd hn hz
    (sl.integral_sections (hl.pencil hm.cover m 1 n))
    (sm.integral_sections (hl.pencil hm.cover 0 1 n))

end WP.NefFoundations
