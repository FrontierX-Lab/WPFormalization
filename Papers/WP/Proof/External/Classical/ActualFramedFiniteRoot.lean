import Papers.WP.Proof.External.Classical.ActualDualHilbertWithoutTopSign

/-! On an integral scheme finite-dimensionality of sections descends
from a positive tensor power without a divisibility hypothesis on sections. -/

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

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}


variable [IsIntegral W] [IsProper q]

theorem unit_in_framed (hf : HasUnitFrames F)
    (h : Nontrivial (globalSpace q F)) : ModuleEmbedding (unit W) F := by
  let _ := proper_noetherian q
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hf.affine_cover
  have hm : Nontrivial (unit W ⟶ F) := by
    let _ : Nontrivial Γ(F, ⊤) := (nativeSections q F).toEquiv.symm.nontrivial
    exact (actualGlobalUnitSectionEquiv F).nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : unit W ⟶ F)
  exact ⟨s, integral_section_mono F O ho e s hs⟩

omit [IsIntegral W] [IsProper q] in
theorem power_embedding (hf : HasUnitFrames F) (s : ModuleEmbedding G H) (j : ℕ) :
    ModuleEmbedding ((powerStep F j).obj G) ((powerStep F j).obj H) := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hf.affine_cover
  obtain ⟨u, hu⟩ := s
  exact ⟨_, powerStep_mono F O ho e u j⟩

omit [IsIntegral W] [IsProper q] in
theorem embedding_sections_finite (s : ModuleEmbedding F G)
    (hg : Module.Finite K (globalSpace q G)) : Module.Finite K (globalSpace q F) := by
  obtain ⟨u, hu⟩ := s
  exact Module.Finite.of_injective _ (global_injective q u)

theorem finite_of_positive_power (hf : HasUnitFrames F) {k : ℕ} (hk : 0 < k)
    (h : Module.Finite K (globalSpace q ((powerStep F k).obj (unit W)))) :
    Module.Finite K (globalSpace q F) := by
  by_cases hn : Nontrivial (globalSpace q F)
  · have hs := (unit_in_framed hf hn).trans (.ofIso (frame_unit hf).some)
    have he (m : ℕ) : ModuleEmbedding F ((powerStep F (m + 1)).obj (unit W)) := by
      induction m with
      | zero => exact .ofIso (frame_unit hf).some
      | succ m ih => exact ih.trans (power_embedding hf hs (m + 1))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact embedding_sections_finite (he m) h
  · let _ := not_nontrivial_iff_subsingleton.mp hn
    infer_instance

end Bivariate
end WP.NefFoundations
