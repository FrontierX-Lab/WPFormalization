import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedStarPresentation
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CutIntegral
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

/-! Integrating the actual ordered rooted star in (R.6). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped BigOperators Classical ENNReal

universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.MatchingNormalization WP.V5.CompetingCuts
open WP.V5.ConnectedIndex

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (o : T.Orbit g n r) (c : Fin (T.cut o).components)
  (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
  (s : PenaltyComplementOrdering (T.cut o) c)

private def starLengthIntegral (D : MulticurveCutData n r) (F : (Fin r → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
    F x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)

private theorem starLengthIntegral_eq {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (hD : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (F : (Fin r → ℝ) → ℝ≥0∞) :
    starLengthIntegral (G := G) D F = starLengthIntegral (G := G) E F := by
  unfold starLengthIntegral
  apply lintegral_congr_ae
  have hs : MeasurableSet {x : Fin r → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : Fin r → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin r, {x : Fin r → ℝ | 0 ≤ x i} by
      ext x
      simp]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).measurableSet
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [I.volumeProduct_eq G x hx hD]

/-- Unfold the full matching fiber of any stable, connected cut
descriptor with the original Euler index. -/
theorem actual_descriptor_orbit_integral (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (E : MulticurveCutData n r) (hE : E.ConnectedWithin Finset.univ)
    (he : (∑ v, E.genus v)+r+1=g+E.components)
    (hs : ∀ i, Stable (E.genus i) (E.boundaryCount i))
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let _ : ∀ a : T.Orbit g n r, Fintype ((T.cut a).Isomorphism E) :=
      fun a => isomorphismFintype (T.cut a) E
    (∑ a : T.Orbit g n r, ∑ _ : (T.cut a).Isomorphism E,
      ∫⁻ X, T.orbitSum a F X ∂G.wpMeasure g n (fun _ => 0)) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (E.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  dsimp only
  let _ (a : T.Orbit g n r) : Fintype ((T.cut a).Isomorphism E) := isomorphismFintype (T.cut a) E
  change _ = starLengthIntegral (G := G) E F
  rw [← connected_class_matching_NN_normalization T E hE g he hs (starLengthIntegral (G := G) E F)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [MI.orbit_integral a hst h11 h20 F hF,←starLengthIntegral_eq I (T.cut_stable a) F]
  rfl

/-- Mirzakhani integration with the entire matching fiber for an actual
ordered star gives its actual unweighted WP length integral. Edge
orientations carry the same quotient as the original orbit formula. -/
theorem actual_ordered_penalty_star_orbit_integral (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    let _ : ∀ a : T.Orbit g n r, Fintype ((T.cut a).Isomorphism E) :=
      fun a => isomorphismFintype (T.cut a) E
    (∑ a : T.Orbit g n r, ∑ _ : (T.cut a).Isomorphism E,
      ∫⁻ X, T.orbitSum a F X ∂G.wpMeasure g n (fun _ => 0)) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (E.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  dsimp only
  let E := orderedPenaltyStar (T.cut o) c hc s
  let _ (a : T.Orbit g n r) : Fintype ((T.cut a).Isomorphism E) := isomorphismFintype (T.cut a) E
  change _ = starLengthIntegral (G := G) E F
  rw [←actual_ordered_penalty_star_NN_normalization T o c hc s (starLengthIntegral (G := G) E F)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [MI.orbit_integral a hst h11 h20 F hF,←starLengthIntegral_eq I (T.cut_stable a) F]
  rfl

/-- The actual ordered star contributes the paper's length-simplex
bound with the same cut's zero-boundary WP product. -/
theorem actual_ordered_penalty_star_orbit_integral_le (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (L : ℝ) (hL : 0 ≤ L) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    let _ : ∀ a : T.Orbit g n r, Fintype ((T.cut a).Isomorphism E) :=
      fun a => isomorphismFintype (T.cut a) E
    (∑ a : T.Orbit g n r, ∑ _ : (T.cut a).Isomorphism E,
      ∫⁻ X, T.orbitSum a (sumLengthTest r L) X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
  dsimp only
  rw [actual_ordered_penalty_star_orbit_integral T o c hc s MI hst h11 h20
    (sumLengthTest r L) (sumLengthTest_measurable r L)]
  change starLengthIntegral (G := G) (orderedPenaltyStar (T.cut o) c hc s) (sumLengthTest r L) ≤ _
  rw [←starLengthIntegral_eq (orderedPenaltyStarIsomorphism (T.cut o) c hc s)
    (T.cut_stable o) (sumLengthTest r L)]
  exact actual_cut_simplex_integral_upper G (T.cut o) (T.cut_stable o)
    (CutGraphData.boundaryCount_pos (T.cut o) hr (T.cut_connected o)) hr L hL

end WP.V5.DenseGeometry
