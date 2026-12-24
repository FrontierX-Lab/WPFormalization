import Papers.WP.Proof.Local.CarrierCounting.Actual
import Papers.WP.Proof.Critical.TrueCutExpectation.Weights
import Papers.WP.Proof.External.GenuineMarkedLengthCut
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The WP disintegration for the constant counting observable of a fixed
carrier type, using the same actual cut descriptor and original cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CarrierCount

open Set MeasureTheory WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.SourceCuspLabels
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

universe u v w z

/-- All genuine star roots of a cut with the prescribed genus, original cusp
count and incident half-side count. A self-edge contributes two incidences. -/
def fixedTypeRoots {n r : ℕ} (D : MulticurveCutData n r)
    (h a k : ℕ) : Finset (Fin D.components) :=
  (eligibleRoots D (2 * h + a + k)).filter fun c =>
    D.genus c = h ∧ CutGraphData.cuspCount D c = a ∧ CutGraphData.degree D c = k

@[simp] theorem mem_fixedTypeRoots {n r : ℕ} (D : MulticurveCutData n r)
    (h a k : ℕ) (c : Fin D.components) :
    c ∈ fixedTypeRoots D h a k ↔
      D.genus c = h ∧ CutGraphData.cuspCount D c = a ∧ CutGraphData.degree D c = k ∧
        ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b) = c := by
  rw [fixedTypeRoots, Finset.mem_filter, mem_eligibleRoots]
  constructor
  · rintro ⟨⟨_, hs⟩, hg, ha, hk⟩
    exact ⟨hg, ha, hk, hs⟩
  · rintro ⟨hg, ha, hk, hs⟩
    exact ⟨⟨by rw [CutGraphData.boundaryCount_eq D c, hg, ha, hk]; omega, hs⟩, hg, ha, hk⟩

private theorem fixedTypeRoots_card_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (h a k : ℕ) :
    (fixedTypeRoots D h a k).card = (fixedTypeRoots E h a k).card := by
  have hmem (c : Fin D.components) : I.vertexEquiv c ∈ fixedTypeRoots E h a k ↔
      c ∈ fixedTypeRoots D h a k := by
    simp only [fixedTypeRoots, Finset.mem_filter, eligibleRoots_isomorphism,
      ← I.genus_eq c, ← I.cuspCount_eq c, ← I.degree_eq c]
  apply Finset.card_bij (fun c _ => I.vertexEquiv c)
  · exact fun c hc => (hmem c).mpr hc
  · exact fun _ _ _ _ he => I.vertexEquiv.injective he
  · intro d hd
    exact ⟨I.vertexEquiv.symm d, (hmem _).mp (by simpa using hd), by simp⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- Literal count of actual ordered component cuts of the given isomorphism
class with each fixed-type physical star root counted once. -/
abbrev actualOrderedFixedTypeCountAtLift (h a k : ℕ) (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) : ℝ≥0∞ :=
  ∑' sigma : Window (A.model g n X) r W,
    let E := descriptor (A.model g n X) (hcA g n X) l labels sigma
    if Nonempty (MulticurveCutData.Isomorphism E D) then
      ((fixedTypeRoots E h a k).card : ℝ≥0∞) else 0

def actualOrderedFixedTypeCount (h a k : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' sigma : Window (A.model g n X) r W,
    let E := descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma
    if Nonempty (MulticurveCutData.Isomorphism E D) then
      ((fixedTypeRoots E h a k).card : ℝ≥0∞) else 0

variable {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

include S0 st in
/-- Exact genuine WP-measure formula at one original cut class for the
unweighted count of fixed-type carriers. The inner measure integral is its
full child volume, with no chosen or signed filling observable. -/
theorem actual_ordered_fixed_type_count_wp_integral_at_original_lift (h a k : ℕ) (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    Measurable (actualOrderedFixedTypeCount A hcA D W beta h a k) ∧
    (∫⁻ X, actualOrderedFixedTypeCount A hcA D W beta h a k X ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
          (((fixedTypeRoots D h a k).card : ℝ≥0∞) * ENNReal.ofReal (D.volumeProduct G x.val)) *
            ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F, _, hInt⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration A hcA W0 S0 D W
    beta st hg hLabels h11 h20 hConnected hEuler
  let obs : CutModuli (W0 := W0) (D := D) S0 st → ℝ≥0∞ :=
    fun _ => ((fixedTypeRoots D h a k).card : ℝ≥0∞)
  obtain ⟨hMeas, _, hLaw⟩ := hInt obs measurable_const (fun _ _ _ => rfl)
  have hEq : actualOrderedFixedTypeCount A hcA D W beta h a k =
      trueShapeSum A hcA beta D W W0 S0 st F obs := by
    funext X
    unfold actualOrderedFixedTypeCount trueShapeSum
    apply tsum_congr
    intro sigma
    dsimp only
    split_ifs with hI
    · exact congrArg (fun v : ℕ => (v : ℝ≥0∞)) (fixedTypeRoots_card_isomorphism hI.some h a k)
    · rfl
  refine ⟨by rw [hEq]; exact hMeas, ?_⟩
  rw [hEq, hLaw]
  congr 1
  apply lintegral_congr
  intro x
  have hm := actual_child_wp_total_mass G D st x.val (fun e => (x.property e).le)
  rw [show (∫⁻ Y : PieceTuple (G := G) D x.val, obs ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) =
      ((fixedTypeRoots D h a k).card : ℝ≥0∞) * pieceWP (G := G) D x.val univ by
    apply lintegral_const, hm]
  have hProd : (∏ c, ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c)
      (D.boundaryLengths x.val c))) = ENNReal.ofReal (D.volumeProduct G x.val) := by
    unfold MulticurveCutData.volumeProduct
    exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).symm
  rw [hProd]

include S0 st in
/-- The exact count disintegration on the lift already supplied by the
original WP source, with every original cusp label retained. -/
theorem actual_ordered_fixed_type_count_wp_integral (h a k : ℕ) (hg : WP.Stable g n)
    (labels : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenWPLift W0 g n hg X).group)
    (hLabels : SourceLabelsAgreeAtLift A hcA W0 (chosenWPLift W0 g n hg) labels hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    let count X := actualOrderedFixedTypeCountAtLift A hcA D W h a k X
      (chosenWPLift W0 g n hg X) (labels X)
    Measurable count ∧
    (∫⁻ X, count X ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
          (((fixedTypeRoots D h a k).card : ℝ≥0∞) * ENNReal.ofReal (D.volumeProduct G x.val)) *
            ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=
  actual_ordered_fixed_type_count_wp_integral_at_original_lift A hcA D W labels W0 S0 st
    h a k hg hLabels h11 h20 hConnected hEuler

/-- Count the same native roots subject to a bound on the sum over distinct
physical cut edges. A repeated incidence contributes no second length. -/
def actualOrderedFixedTypeLengthCount (h a k : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' sigma : Window (A.model g n X) r W,
    let E := descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma
    if (∑ e, (A.model g n X).curves.length (sigma.val e)) ≤ W ∧
        Nonempty (MulticurveCutData.Isomorphism E D) then
      ((fixedTypeRoots E h a k).card : ℝ≥0∞) else 0

theorem actual_ordered_fixed_type_length_count_le (h a k : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    actualOrderedFixedTypeLengthCount A hcA D W beta h a k X ≤
      actualOrderedFixedTypeCount A hcA D W beta h a k X := by
  unfold actualOrderedFixedTypeLengthCount actualOrderedFixedTypeCount
  apply ENNReal.tsum_le_tsum
  intro sigma
  dsimp only
  split_ifs with hLength hShape hShape
  · exact le_rfl
  · exact (hShape hLength.2).elim
  · exact bot_le
  · exact le_rfl

include S0 st in
/-- The native fixed-type count integrates over the total-physical-length
simplex, with the full child WP volume and one Jacobian per cut edge. -/
theorem actual_ordered_fixed_type_length_count_wp_integral (h a k : ℕ) (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    Measurable (actualOrderedFixedTypeLengthCount A hcA D W beta h a k) ∧
    (∫⁻ X, actualOrderedFixedTypeLengthCount A hcA D W beta h a k X
      ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x in {x : Fin r → ℝ | (∀ e, 0 < x e) ∧ (∑ e, x e) ≤ W},
          (((fixedTypeRoots D h a k).card : ℝ≥0∞) *
            ENNReal.ofReal (D.volumeProduct G x)) * ∏ e, ENNReal.ofReal (x e) := by
  let Q : Set (Fin r → ℝ) := {x | (∑ e, x e) ≤ W}
  have hQ : MeasurableSet Q := (isClosed_le (by fun_prop) continuous_const).measurableSet
  let F : (Fin r → ℝ) → ℝ≥0∞ :=
    Q.indicator (fun _ => ((fixedTypeRoots D h a k).card : ℝ≥0∞))
  obtain ⟨hMeas, hInt⟩ := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut
    A hcA W0 S0 beta hg hLabels h11 h20 r D st hConnected hEuler W F
    (measurable_const.indicator hQ)
  have hEq : actualOrderedFixedTypeLengthCount A hcA D W beta h a k =
      trueShapeLengthSum A hcA beta D W F := by
    funext X
    unfold actualOrderedFixedTypeLengthCount trueShapeLengthSum
    apply tsum_congr
    intro sigma
    dsimp only
    split_ifs with hs hd hd
    · have hc := fixedTypeRoots_card_isomorphism hd.some h a k
      simp [F, Q, hs.1, hc]
    · exact (hd hs.2).elim
    · have hL : ¬ (∑ e, (A.model g n X).curves.length (sigma.val e)) ≤ W :=
        fun hL => hs ⟨hL, hd⟩
      simp [F, Q, hL]
    · rfl
  refine ⟨by rw [hEq]; exact hMeas, ?_⟩
  rw [hEq, hInt]
  congr 1
  let B : Set (Fin r → ℝ) := {x | ∀ e, 0 < x e ∧ x e ≤ W}
  let H : (Fin r → ℝ) → ℝ≥0∞ := fun x =>
    (((fixedTypeRoots D h a k).card : ℝ≥0∞) *
      ENNReal.ofReal (D.volumeProduct G x)) * ∏ e, ENNReal.ofReal (x e)
  have hDomain : Q ∩ B = {x : Fin r → ℝ | (∀ e, 0 < x e) ∧ (∑ e, x e) ≤ W} := by
    ext x
    change ((∑ e, x e) ≤ W ∧ ∀ e, 0 < x e ∧ x e ≤ W) ↔
      (∀ e, 0 < x e) ∧ (∑ e, x e) ≤ W
    constructor
    · exact fun ⟨hL, hx⟩ => ⟨fun e => (hx e).1, hL⟩
    · rintro ⟨hx, hL⟩
      refine ⟨hL, fun e => ⟨hx e, ?_⟩⟩
      exact (Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ e)).trans hL
  change (∫⁻ x in B, F x * ENNReal.ofReal (D.volumeProduct G x) *
    ∏ e, ENNReal.ofReal (x e)) = ∫⁻ x in _, H x
  rw [← hDomain, ← Measure.restrict_restrict hQ, ← lintegral_indicator hQ]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Q <;> simp [F, H, hx]

end WP.V5.Stage1.CarrierCount
