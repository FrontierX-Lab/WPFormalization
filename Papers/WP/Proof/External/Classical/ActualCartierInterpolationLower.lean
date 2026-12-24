import Papers.WP.Proof.External.Classical.ActualCartierInterpolationSquare

/-! The positive section count from a single finite cut of the second curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.SectionConormal.Comparison

variable {T Y : Scheme.{0}} (b : Y ⟶ T) (L : T.Modules) {ι : Type}
    (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

local notation "G" => Scheme.Modules.pushforward b
local notation "P" => Scheme.Modules.pullback b
local notation "N" => lineStep L
local notation "ρ" => WP.Geometry.SectionConormal.evaluation b

variable {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)}

local notation "Q" => columnPower L O F
local notation "R" => powerStep (Q 1)

include hO F in
theorem cartier_lower [IsProper q] [IsIntegral T] [IsIntegral Y] [IsClosedImmersion b]
    (db : topologicalKrullDim Y ≤ 1) (hb : lineDual (Q 1) ≅ ideal b)
    (Z : SurfacePointCut q) (yy : CartierPoint b (Q 1) Z)
    (hi : Interpolates q (Q 1) (WP.Geometry.SectionConormal.evaluation Z.i)) :
    ∃ v : ℝ, ∀ n : ℕ, Module.Finite K (globalSpace q (Q n)) ∧
      2 * (n : ℝ) * v + (Z.rank : ℝ) * n * (n + 1 : ℝ) ≤
        2 * (Module.finrank K (globalSpace q (Q n)) : ℝ) := by
  let _ := proper_noetherian q
  let _ := proper_noetherian (b ≫ q)
  let e := actualFramedLinePower_overFrame L O F 1
  obtain ⟨p, f, g, hg, hp, sq, hz⟩ := cartier_interpolation_square b (Q 1) O hO e yy
  let _ := closed_evaluation_epi b
  let S := ShortComplex.mk (inclusion b) ρ (inclusion_evaluation b)
  have hs : S.ShortExact := { exact := ShortComplex.exact_kernel ρ }
  let d : (lineStep (Q 1)).obj (ideal b) ≅ unit T :=
    (lineStep (Q 1)).mapIso hb.symm ≪≫ lineTwist_cancel (Q 1) O hO e (unit T)
  have ha : Module.Finite K (globalSpace q (unit T)) := by
    let _ := unitSections_finite q
    exact Module.Finite.equiv (nativeSections q (unit T)).symm
  have hcurve (j : ℕ) : Module.Finite K (globalSpace q ((R j).obj (cutModule b))) := by
    have hc := positiveTower_finite L O F hO b db (curveFinite_cut q b db)
      (yy.sequence b (Q 1) O hO e) j
    exact (hc.transfer (powerStep_iso L O F (cutModule b) j hO).symm).fin₀
  have hh : Interpolates q (Q 1) (ρ ≫ p) := by rw [hp]; exact hi
  obtain ⟨v, hv⟩ := finite_cut_lower q (Q 1) O hO e (inclusion b) ρ (inclusion_evaluation b)
    hs d Z p f g sq hz hh ha hcurve
  refine ⟨v, ?_⟩
  intro n
  obtain ⟨hn, lower⟩ := hv n
  let l := globalIso q (powerStep_iso L O F (unit T) n hO ≪≫ lineTwist_unit L O F hO n)
  rw [l.finrank_eq] at lower
  exact ⟨Module.Finite.equiv l, lower⟩

end WP.NefFoundations.NativeCuts
