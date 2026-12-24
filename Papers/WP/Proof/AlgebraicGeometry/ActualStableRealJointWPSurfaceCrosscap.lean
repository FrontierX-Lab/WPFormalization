import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGlide
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Charts

/-! The glide reflection of a Möbius strip is incompatible with a complex atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups ComplexConjugate unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Stage1.CollarInjectivity
open WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
open LeanEval.Topology.ClassificationOfSurfaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem strip_local (f : C(ℝ × ℝ, M))
    (hf : ∀ p q, f p = f q →
      ∃ k : ℤ, p.1 = q.1 + k ∧ p.2 = (-1 : ℝ) ^ k * q.2) : IsLocalHomeomorph f := by
  let : ChartedSpace (ℝ × ℝ) ℂ := Complex.equivRealProdCLM.toHomeomorph.symm.chartedSpace
  let := ChartedSpace.comp (ℝ × ℝ) ℂ M
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (x.1 - 1 / 3) (x.1 + 1 / 3)
  have hu : IsOpen U := isOpen_Ioo.preimage continuous_fst
  have hx : x ∈ U := by
    change x.1 - 1 / 3 < x.1 ∧ x.1 < x.1 + 1 / 3
    constructor <;> linarith
  have hi : Injective (U.domRestrict f) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    obtain ⟨k, h₁, h₂⟩ := hf p q he
    change x.1 - 1 / 3 < p.1 ∧ p.1 < x.1 + 1 / 3 at hp
    change x.1 - 1 / 3 < q.1 ∧ q.1 < x.1 + 1 / 3 at hq
    have hlo : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have hhi : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    have hk : k = 0 := by omega
    exact Subtype.ext (Prod.ext (by simpa [hk] using h₁) (by simpa [hk] using h₂))
  let _ : Nonempty U := ⟨⟨x, hx⟩⟩
  let _ : ChartedSpace (ℝ × ℝ) U := hu.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hc : Continuous (U.domRestrict f) := f.continuous.comp continuous_subtype_val
  exact ⟨U, hu.mem_nhds hx, .of_continuous_injective_isOpenMap hc hi (charted_isOpenMap _ hc hi)⟩

theorem no_crosscap [IsManifold 𝓘(ℂ) ∞ M] (p b : ℕ) (hp : 1 ≤ p) :
    ¬ Nonempty (M ≃ₜ Quot (NonOrientableRel p b)) := by
  rintro ⟨e⟩
  obtain ⟨f, hd, hf⟩ := exists_canonical_crosscap_strip p b hp
  let u : C(ℝ × ℝ, M) := ⟨e.symm ∘ f, e.symm.continuous.comp f.continuous⟩
  have hu := strip_local u (fun s t he => hf s t (e.symm.injective he))
  let E := Complex.equivRealProdCLM.toHomeomorph
  apply no_glide (hu.comp E.isLocalHomeomorph)
  intro z
  have h : E (glide z) = (z.re + 1, -z.im) := by
    change ((conj z + 1).re, (conj z + 1).im) = _
    simp
  rw [Function.comp_apply, h]
  exact congrArg e.symm (hd z.re z.im)

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
