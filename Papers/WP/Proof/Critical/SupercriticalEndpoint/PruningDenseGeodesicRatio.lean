import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseGapLimit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCompactCapMoments
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCheeger

/-! Same-sample comparison of the actual gap and the geodesic Cheeger infimum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.EndpointWaists
open WP.V5.Stage1.PruningScoreLawTransfer WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualSourceNoncompact
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal _root_.Topology

private lemma ordered_first_lt_iff (ξ : PointMeasure ℝ≥0) (t : ℝ≥0) :
    orderedPoint ξ 0 < (t : ℝ≥0∞) ↔
      ∃ s : ℝ≥0, s < t ∧ 0 < ξ.count ℝ≥0 (nnrealPrefixWindow s) := by
  constructor
  · intro h
    obtain ⟨a, ha, hat⟩ := exists_between h
    have haf : a ≠ ∞ := hat.ne_top
    let s := a.toNNReal
    have he : (s : ℝ≥0∞) = a := ENNReal.coe_toNNReal haf
    exact ⟨s, ENNReal.coe_lt_coe.mp (he ▸ hat),
      (orderedPoint_le_iff ξ 0 s).mp (he.symm ▸ ha.le)⟩
  · rintro ⟨s, hs, hn⟩
    exact ((orderedPoint_le_iff ξ 0 s).mpr hn).trans_lt (ENNReal.coe_lt_coe.mpr hs)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)

/-- On the original common-boundary comparison event the full first cap score
is exactly the rescaled geodesic infimum, whenever it is inside the window. -/
theorem commonBoundaryCheegerInf_eq_first_cap_score {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (W : ℝ≥0)
    (hcmp : ∀ t ∈ Icc (0 : ℝ) (W : ℝ), X ∈ physicalCommonBoundaryRatioEvent A g n
      (t / (2 * Real.pi * denseS P g n)) ↔ 0 < capScoreCount H X t univ)
    (hfirst : orderedPoint (originalCapScorePoint H X univ) 0 < (W : ℝ≥0∞)) :
    commonBoundaryCheegerInf A X ≠ ∞ ∧
      (orderedPoint (originalCapScorePoint H X univ) 0).toReal =
        (2 * Real.pi * denseS P g n) * (commonBoundaryCheegerInf A X).toReal := by
  let D := 2 * Real.pi * denseS P g n
  have hD : 0 < D := mul_pos (by positivity) (dense_parameters_positive P g n hg hn).2.2.2.2
  let cap := orderedPoint (originalCapScorePoint H X univ) 0
  let geo := commonBoundaryCheegerInf A X
  have hlt (t : ℝ≥0) (ht : t ≤ W) : geo < ENNReal.ofReal ((t : ℝ) / D) ↔ cap < (t : ℝ≥0∞) := by
    rw [commonBoundaryCheegerInf_lt_iff_capScore A hg hn X W hcmp t
      ⟨t.property, NNReal.coe_le_coe.mpr ht⟩, ordered_first_lt_iff]
    constructor
    · rintro ⟨s, ⟨hs₀, hst⟩, hs⟩
      exact ⟨⟨s, hs₀⟩, hst, by rwa [originalCapScorePoint_prefix_count H hg hn]⟩
    · rintro ⟨s, hst, hs⟩
      exact ⟨s, ⟨s.property, hst⟩, by rwa [originalCapScorePoint_prefix_count H hg hn] at hs⟩
  have hgeo := (hlt W le_rfl).mpr hfirst
  have hgeof : geo ≠ ∞ := hgeo.ne_top
  have hcapf : cap ≠ ∞ := hfirst.ne_top
  have hcoeff (t : ℝ≥0) (ht : t ≤ W) : D * geo.toReal < (t : ℝ) ↔ cap.toReal < (t : ℝ) := by
    have hreal : geo.toReal < (t : ℝ) / D ↔ geo < ENNReal.ofReal ((t : ℝ) / D) := by
      have he : (ENNReal.ofReal ((t : ℝ) / D)).toReal = (t : ℝ) / D :=
        ENNReal.toReal_ofReal (div_nonneg t.property hD.le)
      have hlt := ENNReal.toReal_lt_toReal hgeof (b := ENNReal.ofReal ((t : ℝ) / D))
        ENNReal.ofReal_ne_top
      exact Eq.mp (congrArg (fun u : ℝ => geo.toReal < u ↔
        geo < ENNReal.ofReal ((t : ℝ) / D)) he) hlt
    rw [lt_div_iff₀ hD, mul_comm geo.toReal] at hreal
    exact hreal.trans ((hlt t ht).trans
      (ENNReal.toReal_lt_toReal hcapf (b := (t : ℝ≥0∞)) ENNReal.coe_ne_top).symm)
  have hcapW := (ENNReal.toReal_lt_toReal hcapf ENNReal.coe_ne_top).mpr hfirst
  have hgeoW := (hcoeff W le_rfl).mpr hcapW
  let x : ℝ≥0 := ⟨cap.toReal, ENNReal.toReal_nonneg⟩
  let y : ℝ≥0 := ⟨D * geo.toReal, mul_nonneg hD.le ENNReal.toReal_nonneg⟩
  refine ⟨hgeof, le_antisymm ?_ ?_⟩
  · apply le_of_not_gt
    intro h
    exact (lt_irrefl (x : ℝ)) ((hcoeff x hcapW.le).mp h)
  · apply le_of_not_gt
    intro h
    exact (lt_irrefl (y : ℝ)) ((hcoeff y hgeoW.le).mpr h)

variable {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

/-- On the original WP lift, the physical gap survival event equals
the empty PS prefix event below the quarter threshold. -/
theorem source_gap_PS_gt_iff_prefix_void {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0)
    (hquarter : (t : ℝ) / (physicalP * denseS P g n) < 1 / 4) :
    (t : ℝ) < (physicalP * denseS P g n) * sourceActualGap W hGraph g n X ↔
      (sourceDenseSpectrumPoint W hGraph R g n X).count ℝ≥0 (nnrealPrefixWindow t) = 0 := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let F := literalFamily W hGraph g n hs
  let ξ := actualLowPoint F (R.lowCounting g n hs) X
  have hsource : firstGap ξ = sourceActualGap W hGraph g n X := by
    rw [sourceActualGap, dite_eq_left hs]
    exact WP.V5.Stage1.CriticalActualGap.firstGap_actual_measure
      (F.lift X).group (F.graph X) (R.lowCounting g n hs X)
      (actual_source_cusp_not_compact W g n hs X (by omega))
  have hPS : 0 < physicalP * denseS P g n :=
    mul_pos (by unfold physicalP; positivity) (dense_parameters_positive P g n hg hn).2.2.2.2
  rw [← hsource, mul_comm (physicalP * denseS P g n), ← div_lt_iff₀ hPS,
    WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void ξ _ hquarter]
  have hprefix := sourceDenseSpectrumPoint_prefix_measure W hGraph R g n hg hn X t
  change (sourceDenseSpectrumPoint W hGraph R g n X).toMeasure (nnrealPrefixWindow t).carrier =
    ξ.toMeasure {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g n)} at hprefix
  rw [← hprefix, PointMeasure.count_spec, Nat.cast_eq_zero]

/-- Relative control of the actual gap by the actual common-boundary geodesic
infimum on the same surface and the same whole-window pruning event. -/
theorem source_gap_geodesic_ratio_bounds {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (U ζ : ℝ≥0) (hζ : ζ < 1)
    (hquarter : (U : ℝ) / (physicalP * denseS P g n) < 1 / 4)
    (hcmp : ∀ t ∈ Icc (0 : ℝ) (U : ℝ), X ∈ physicalCommonBoundaryRatioEvent A g n
      (t / (2 * Real.pi * denseS P g n)) ↔ 0 < capScoreCount H X t univ)
    (hsand : ∀ t ≤ U,
      let ξ := sourceDenseSpectrumPoint W hGraph R g n X
      let y := originalCapScorePoint H X univ
      y.count ℝ≥0 (nnrealPrefixWindow ((1 - ζ) * t)) ≤ ξ.count ℝ≥0 (nnrealPrefixWindow t) ∧
        ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ y.count ℝ≥0 (nnrealPrefixWindow ((1 + ζ) * t)))
    (hfirst : orderedPoint (originalCapScorePoint H X univ) 0 < (((1 - ζ) * U : ℝ≥0) : ℝ≥0∞)) :
    let geo := (commonBoundaryCheegerInf A X).toReal
    0 < geo ∧ geo ≤ (U : ℝ) / (2 * Real.pi * denseS P g n) ∧
      1 / (Real.pi * (1 + (ζ : ℝ))) ≤ sourceActualGap W hGraph g n X / geo ∧
      sourceActualGap W hGraph g n X / geo ≤ 1 / (Real.pi * (1 - (ζ : ℝ))) := by
  let Y := originalCapScorePoint H X univ
  let cap := orderedPoint Y 0
  let q := cap.toNNReal
  have hsmall : (1 - ζ) * U ≤ U := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (tsub_le_self : (1 - ζ : ℝ≥0) ≤ 1) U.property
  have hcU : cap < (U : ℝ≥0∞) := hfirst.trans_le (ENNReal.coe_le_coe.mpr hsmall)
  have hq : (q : ℝ≥0∞) = cap := ENNReal.coe_toNNReal hcU.ne_top
  have hqU : q < (1 - ζ) * U := ENNReal.coe_lt_coe.mp (hq.symm ▸ hfirst)
  have hqpos : 0 < q := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have hzero : cap = 0 := hq.symm.trans (by rw [hz]; rfl)
    have hle : orderedPoint Y 0 ≤ ((0 : ℝ≥0) : ℝ≥0∞) := hzero.le
    have hcnt := (orderedPoint_le_iff Y 0 0).mp hle
    have hm := Y.count_spec ℝ≥0 (nnrealPrefixWindow 0)
    have he : (nnrealPrefixWindow 0).carrier = ({0} : Set ℝ≥0) := by
      ext x
      change x ≤ 0 ↔ x = 0
      exact nonpos_iff_eq_zero
    rw [he, originalCapScorePoint_no_zero H hg hn X univ] at hm
    exact (Nat.ne_of_gt hcnt) (by exact_mod_cast hm.symm)
  obtain ⟨_, hgeo⟩ := commonBoundaryCheegerInf_eq_first_cap_score A hg hn X U hcmp hcU
  let geo := (commonBoundaryCheegerInf A X).toReal
  let D := 2 * Real.pi * denseS P g n
  let S := physicalP * denseS P g n
  have hD : 0 < D := mul_pos (by positivity) (dense_parameters_positive P g n hg hn).2.2.2.2
  have hDS : S = Real.pi * D := by unfold S D physicalP; ring
  have hS : 0 < S := by rw [hDS]; positivity
  have hgeo' : (q : ℝ) = D * geo := hgeo
  have hgeopos : 0 < geo := by
    have he : 0 < D * geo := hgeo' ▸ NNReal.coe_pos.mpr hqpos
    by_contra! hno
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos hD.le hno)
  let Z := sourceActualGap W hGraph g n X
  let L := Y.count ℝ≥0
  have htζ : 0 < 1 - ζ := tsub_pos_iff_lt.mpr hζ
  let up := q / (1 - ζ)
  have hup : up ≤ U := (div_le_iff₀ htζ).mpr (by simpa only [mul_comm U] using hqU.le)
  have hJ (t : ℝ≥0) (ht : t ≤ U) :
      (t : ℝ) < S * Z ↔
        (sourceDenseSpectrumPoint W hGraph R g n X).count ℝ≥0 (nnrealPrefixWindow t) = 0 :=
    source_gap_PS_gt_iff_prefix_void A W hGraph R hg hn X t
      ((div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hS.le).trans_lt hquarter)
  have hcapcount : 0 < L (nnrealPrefixWindow ((1-ζ) * up)) := by
    have hqe : (1 - ζ) * up = q := by
      unfold up
      rw [mul_comm, div_mul_cancel₀ _ htζ.ne']
    rw [hqe]
    exact (orderedPoint_le_iff Y 0 q).mp hq.ge
  have hzup : S * Z ≤ (up : ℝ) := le_of_not_gt (fun h =>
    (Nat.ne_of_gt (hcapcount.trans_le (hsand up hup).1)) ((hJ up hup).mp h))
  have hzU : S * Z ≤ (U : ℝ) := hzup.trans (NNReal.coe_le_coe.mpr hup)
  have hZ₀ : 0 ≤ S * Z := by
    by_contra! hz
    have hpos : 0 < (sourceDenseSpectrumPoint W hGraph R g n X).count ℝ≥0 (nnrealPrefixWindow 0) :=
      Nat.pos_of_ne_zero (fun hc => not_lt_of_ge hz.le ((hJ 0 bot_le).mpr hc))
    have hr : cap ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [mul_zero] using
        (orderedPoint_le_iff Y 0 ((1 + ζ) * 0)).mpr (hpos.trans_le (hsand 0 bot_le).2)
    exact hqpos.not_ge (ENNReal.coe_le_coe.mp (hq.symm ▸ hr))
  let x : ℝ≥0 := ⟨S * Z, hZ₀⟩
  have hxU : x ≤ U := hzU
  have hxcount : 0 < (sourceDenseSpectrumPoint W hGraph R g n X).count ℝ≥0 (nnrealPrefixWindow x) :=
    Nat.pos_of_ne_zero (fun ht => (lt_irrefl (S * Z)) ((hJ x hxU).mpr ht))
  have hqlo : q ≤ (1 + ζ) * x := by
    apply ENNReal.coe_le_coe.mp
    rw [hq]
    exact (orderedPoint_le_iff Y 0 _).mpr (hxcount.trans_le (hsand x hxU).2)
  have hd : 0 < 1 - (ζ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hζ)
  have hu : 0 < 1 + (ζ : ℝ) := by positivity
  have hupper : S * Z ≤ (q : ℝ) / (1 - (ζ : ℝ)) := by
    simpa only [up, NNReal.coe_div, NNReal.coe_sub hζ.le, NNReal.coe_one] using hzup
  have hlower : (q : ℝ) ≤ (1 + (ζ : ℝ)) * (S * Z) := by
    have hx : (x : ℝ) = S * Z := rfl
    have hh := NNReal.coe_le_coe.mpr hqlo
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, hx] at hh
    exact hh
  change 0 < geo ∧ geo ≤ _ ∧ 1 / _ ≤ Z / geo ∧ Z / geo ≤ 1 / _
  refine ⟨hgeopos, (le_div_iff₀ hD).2 ?_, (le_div_iff₀ hgeopos).2 ?_,
    (div_le_iff₀ hgeopos).2 ?_⟩
  · rw [mul_comm geo, ← hgeo']
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp (hq.symm ▸ hcU.le))
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos Real.pi_pos hu)]
    rw [hgeo', hDS] at hlower
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hlower]
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos Real.pi_pos hd)]
    have hh := (le_div_iff₀ hd).mp hupper
    rw [hgeo', hDS] at hh
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hh]

end WP.V5.Stage1.PruningCapScoreComparison
