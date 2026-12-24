import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceWindowLengthSum
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceLengthCosets
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutWP
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorReferenceRealization

/-! Exact original length observations unfold to the literal ordered
reference cut cover with its calibrated original WP measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 650000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance lengthIntegralDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L[X]).group :=
  source_lift_discrete (A.model g n X).surface (L[X])
local instance lengthIntegralFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L[X]).group ℍ :=
  source_lift_free (A.model g n X).surface (L[X])
local instance lengthIntegralAction : MulAction K (MarkedClass P) := (S).markingAction.action

local notation "D₀[" l "," a "," ha "]" =>
  cutData (l).group (prescribedNativeTuple R l a)
    (prescribedNativeTuple_simple_disjoint R l a ha).1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.2
    (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)
local notation "b[" a "]" => fun i : Fin r => (a i).deck

/-- The original accurate length sum is Borel. Its full WP integral
unfolds to the same physical ordered test on the genuine reference cover. -/
theorem original_reference_shape_length_integral
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (trueShapeLengthSum A hc (g := g) (n := n) β (D₀[l,a,ha]) W F) ∧
    (∫⁻ X, trueShapeLengthSum A hc (g := g) (n := n) β (D₀[l,a,ha]) W F X ∂G.wpMeasure g n (fun _ => 0)) =
      (∫⁻ z, originalReferenceOrderedCutLengthTest S (b[a]) W F z ∂referenceOrderedCutWP S (b[a])) := by
  let b := b[a]
  let T := originalReferenceOrderedCutLengthTest S b W F
  obtain ⟨τ,_,hτ,hUnfold⟩ := referenceOrderedCutWP_lintegral S b
  obtain ⟨hMeas,hInt⟩ := hUnfold T (measurable_originalReferenceOrderedCutLengthTest S b W F hF)
  have hEq (q : G.Moduli g n (fun _ => 0)) : trueShapeLengthSum A hc (g := g) (n := n) β (D₀[l,a,ha]) W F q =
      ∑' c : K ⧸ referenceOrderedTupleStabilizer M b, T (markedToReferenceOrderedCutCover S b (c.out⁻¹ • τ q)) := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (τ q)
    have hp : toMarkedClass ρ = τ q := hρ
    have hX : (S).moduli (toUnmarkedClass ρ) = q := (congrArg (S).q hp).trans (hτ q)
    rw [← hp]
    exact (trueShapeLengthSum_eq_reference_orbit_lengths A hc W₀ hg q l a ha β hLabels ρ hX W F).trans
      (tsum_original_reference_lengths_eq_cosets S b ρ W F)
  rw [funext hEq]
  exact ⟨hMeas,hInt⟩

/-- A labelled change of the whole prescribed descriptor preserves every
actual ordered window and its physical length test. -/
theorem trueShapeLengthSum_eq_of_descriptor_isomorphism
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    {D E : MulticurveCutData n r} (e : D.Isomorphism E) (W : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) :
    trueShapeLengthSum A hc (g := g) (n := n) β D W F =
      trueShapeLengthSum A hc (g := g) (n := n) β E W F := by
  classical
  funext X
  unfold trueShapeLengthSum
  apply tsum_congr
  intro ω
  have h : Nonempty ((descriptor (A.model g n X) (hc g n X) (L[X]) (β X) ω).Isomorphism D) ↔
      Nonempty ((descriptor (A.model g n X) (hc g n X) (L[X]) (β X) ω).Isomorphism E) :=
    ⟨fun w => w.map (fun w₀ => w₀.trans e),fun w => w.map (fun w₀ => w₀.trans e.symm)⟩
  rw [h]

/-- The same original WP unfolding works for any descriptor isomorphic
to the literal reference cut. -/
theorem original_reference_shape_length_integral_of_descriptor
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (D : MulticurveCutData n r) (hD : (D₀[l,a,ha]).Isomorphism D)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (trueShapeLengthSum A hc (g := g) (n := n) β D W F) ∧
    (∫⁻ X, trueShapeLengthSum A hc (g := g) (n := n) β D W F X ∂G.wpMeasure g n (fun _ => 0)) =
      (∫⁻ z, originalReferenceOrderedCutLengthTest S (b[a]) W F z ∂referenceOrderedCutWP S (b[a])) := by
  rw [← trueShapeLengthSum_eq_of_descriptor_isomorphism A hc β hD W F]
  exact original_reference_shape_length_integral A hc W₀ hg l a ha β hLabels W F hF

/-- All original admissible shapes have measurable physical length sums,
with their exact WP integral on a genuine reference cover. -/
theorem exists_original_reference_cover_shape_length_integral
    (Slices : ClassicalBorderedSlices W₀)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∃ (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a),
      Nonempty ((D₀[l,a,ha]).Isomorphism D) ∧
      Measurable (trueShapeLengthSum A hc (g := g) (n := n) β D W F) ∧
      (∫⁻ X, trueShapeLengthSum A hc (g := g) (n := n) β D W F X ∂G.wpMeasure g n (fun _ => 0)) =
        (∫⁻ z, originalReferenceOrderedCutLengthTest S (b[a]) W F z ∂referenceOrderedCutWP S (b[a])) := by
  obtain ⟨a,ha,⟨hD⟩⟩ := exists_original_reference_cut_of_stable_descriptor
    A hc W₀ Slices hg β hLabels l D st hConn hEuler
  exact ⟨a,ha,⟨hD⟩,original_reference_shape_length_integral_of_descriptor A hc W₀ hg l a ha β hLabels D hD W F hF⟩

end WP.V5.GenuineChildCut
