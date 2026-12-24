import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCutRecognition
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualOriginalCutCompletion
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! Actual cut regions, boundary topology and intrinsic completions on canonical WP moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

private theorem realization_counts {P : PsiTheory} {G : WeilPeterssonGeometry.{0, 0} P}
    {H : HyperbolicCurveGeometry.{0, 0, 0} G} {A : AmbientRealization H}
    {T : MulticurveTopology.{0, 0, 0, 0} G H} {g n r : ℕ}
    {o : T.Orbit g n r} {x : G.Moduli g n (fun _ => 0)}
    {κ : Fin r → H.Primitive g n x} {ho : T.orbitMem o x κ}
    (R : CutComponentRealization A T o x κ ho) (c : Fin (T.cut o).components)
    (hR : RecognizesPants (R.piece c).model) :
    HasPantsTopology (R.piece c).model ↔
      (T.cut o).genus c = 0 ∧ Nat.card {j : Fin n // (T.cut o).cuspVertex j = c} = 2 ∧
      Nat.card {e : Fin r × Fin 2 // (T.cut o).edgeVertex e = c} = 1 := by
  unfold RecognizesPants at hR
  rw [hR, R.genus_eq, ← Nat.card_congr (R.cuspEquiv c), ← Nat.card_congr (R.halfSideEquiv c),
    Nat.card_fin, Nat.card_fin]

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I h
local notation "R" => actualCanonicalWPCutComponentRealization I h

set_option maxHeartbeats 1800000 in
-- The two completion records have dependent chamber, region and boundary indices.
/-- All six fields refer to the same genuine cut components on the original
WP source. The completion field also compares cuts with different edge sets. -/
def actualCanonicalWPCuts : ActualCutRealizationData A T₀ (AC).complete_domain where
  cut := fun o x κ ho => R o x κ ho
  region := fun o x κ ho => actual_canonical_WP_cut_component_region I h o x κ ho
  boundary := fun o x κ ho => actual_canonical_WP_cut_component_boundary I h o x κ ho
  twoCusp := fun o x κ ho => ⟨fun c hg hn hb =>
    (realization_counts (R o x κ ho) c
      (actual_canonical_WP_cut_recognizes_pants I h o x κ ho c)).mpr ⟨hg, hn, hb⟩⟩
  pantsType := fun o x κ ho => ⟨fun c =>
    (realization_counts (R o x κ ho) c
      (actual_canonical_WP_cut_recognizes_pants I h o x κ ho c)).mp⟩
  cut_completion := fun {g n _} o x κ ho c {_} p τ hp =>
    actual_cut_completion_realization ((AC).complete_domain g n x)
      ((R o x κ ho).piece c) (actual_canonical_WP_cut_component_region I h o x κ ho c)
      (actual_canonical_WP_cut_component_boundary I h o x κ ho c)
      (R p x τ hp) (actual_canonical_WP_cut_component_region I h p x τ hp)
      (actual_canonical_WP_cut_component_boundary I h p x τ hp)

end WP.V5.GenuineChildCut
