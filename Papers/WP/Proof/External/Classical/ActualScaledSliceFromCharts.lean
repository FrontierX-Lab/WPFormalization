import Papers.WP.Proof.External.Classical.ActualPencilFlagFromGeneratedCharts

/-! Scaled slices from two independent very ample systems. Their
underlying primitive divisor classes need no generating sections. -/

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

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q]

/-- A single generating system gives integral members on every closed
integral subscheme of dimension at least two. -/
theorem HasGeneratedCharts.integral_sections (h : HasGeneratedCharts q L) :
    IntegralSectionsAboveCurve L := by
  intro T t ht hi hd
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
  let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
  let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  have hf := h.cover.pullback t
  have hg : HasGeneratedCharts (t ≫ q) ((Scheme.Modules.pullback t).obj L) := by
    intro x
    obtain ⟨U, hu, hm⟩ := h (t x)
    exact ⟨t ⁻¹ᵁ U, hu, hm.restrict t⟩
  obtain ⟨B, ⟨⟨u, hu⟩⟩, hv⟩ := hg.independent hd
  let _ : Nonempty B.val := ⟨⟨u, hu⟩⟩
  obtain ⟨S, hs, hc⟩ := finite_tests_for_prime_chart hf.frames B u hu
  obtain ⟨s, ha, hp⟩ := hv.avoiding B.property hf.generated (hs.insert u)
  exact ⟨s, (ha u (Set.mem_insert _ _)).ne_zero, hf.frames,
    hc s (fun x hx => ha x (Set.mem_insert_of_mem _ hx)) hp⟩

variable {J : CartierPairing A q} {x y : A} {I : A →ₗ[ℝ] ℝ} {r s : ℝ}

/-- A single scale for the two systems suffices. Only the restriction
identities for these systems and the trivial class enter this proof. -/
theorem scaled_slice_of_generated_systems [IsIntegral W]
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hx : J.represents L (s • x)) (hy : J.represents M (s • y))
    (ho : J.represents (unit W) 0) (hs : s ≠ 0)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d k : ℕ} (hW : topologicalKrullDim W ≤ ↑d) (hk : 1 ≤ k) (hd : k < d)
    (hz : I (x ^ (d - k) * y ^ k) ≠ 0) :
    ScaledInterpolatingCartierSlice K (fun i => I (x ^ (d - i) * y ^ i)) k := by
  suffices MixedCartierFlagSlice q L M (d - (k + 1)) (k - 1) from
    this.scaled hx hy hr hs hr' hk hd
  refine .of_integral_sections hx hy ho hl.cover hm hl.integral_sections
    hm.integral_sections ?_ ?_
  · rw [show d - (k + 1) + (k - 1) + 2 = d by omega]
    exact hW
  rw [show d - (k + 1) + 1 = d - k by omega, show k - 1 + 1 = k by omega,
    hr, smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    show d - k + k = d by omega, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ hs) (mul_ne_zero hr' hz)

end WP.NefFoundations
