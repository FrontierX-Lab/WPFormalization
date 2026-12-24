import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeNestedPairCount
import Papers.WP.Proof.Geometry.ActualNativeTwoCutNesting

/-! Count the genuinely nested planar chambers in Lemma 18.2. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxSynthPendingDepth 3
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.NestedPlanarOrbits
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.DenseGeometry
open WP.RandomGeometry WP.RandomGeometry.PlanarCut
open MarkedCut WP.V5.SourceCuspLabels

section PhysicalCut
variable (C₀ : BorderedGeometry.{u,v}) (hc₀ : C₀.surface.domain = univ)
  (L₀ : SL2Lift (sourceDeck C₀.surface))
local instance : DiscreteTopology L₀.group := source_lift_discrete C₀.surface L₀
local instance : IsCancelSMul L₀.group ℍ := source_lift_free C₀.surface L₀
variable {n : ℕ} (β₀ : Fin n ≃ ParabolicCuspClass L₀.group)
  {d : ℝ} (σ₀ : Window C₀ 2 d)
local notation "D₀" => descriptor C₀ hc₀ L₀ β₀ σ₀

private def sourceGeometricCapTest (ok : Fin 2 → ℕ → Prop) : Prop := by
  let κ₀ : Fin 2 → Classes.Primitive L₀.group := nativeTuple C₀ hc₀ L₀ σ₀
  refine NestedGeometricCapTest L₀.group κ₀ ?_ ?_ ?_
    (source_lift_finite_area C₀.surface hc₀ L₀) β₀ ok
  · exact nativeTuple_injective C₀ hc₀ L₀ σ₀
  · exact nativeTuple_simple C₀ hc₀ L₀ σ₀
  · exact nativeTuple_disjoint C₀ hc₀ L₀ σ₀

private theorem source_geometric_cap_test_iff {g : ℕ} (hg : 1 ≤ g)
    (hEuler : (∑ a : Fin (D₀).components, (D₀).genus a)+2+1 = g+(D₀).components)
    (ok : Fin 2 → ℕ → Prop) :
    sourceGeometricCapTest C₀ hc₀ L₀ β₀ σ₀ ok ↔
      ∃ S₀ S₁ : Finset (Fin n), (D₀).PlanarSide 0 S₀ ∧ (D₀).PlanarSide 1 S₁ ∧ S₁ ⊂ S₀ ∧
        ok 0 S₀.card ∧ ok 1 S₁.card := by
  let κ₀ : Fin 2 → Classes.Primitive L₀.group := nativeTuple C₀ hc₀ L₀ σ₀
  exact nested_geometric_cap_test_iff L₀.group κ₀ _ _ _
    (source_lift_finite_area C₀.surface hc₀ L₀) β₀ hg hEuler ok

private theorem source_descriptor_euler (hN : C₀.cusps = n) (hB : C₀.boundaries = 0) :
    (∑ a : Fin (D₀).components,(D₀).genus a)+2+1=C₀.genus+(D₀).components :=
  WP.V5.Stage1.OriginalMarkedCut.cut_euler C₀ hc₀ L₀ (nativeTuple C₀ hc₀ L₀ σ₀)
    (nativeTuple_injective C₀ hc₀ L₀ σ₀) (nativeTuple_simple C₀ hc₀ L₀ σ₀)
    (nativeTuple_disjoint C₀ hc₀ L₀ σ₀) β₀ hN hB
end PhysicalCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {g n : ℕ} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (X : G.Moduli g n (fun _ => 0)) {δ : ℝ}
local notation "B" => A.model g n X
local notation "l" => chosenAmbientWPLift W₀ g n X
local instance : DiscreteTopology (l).group := source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := source_lift_free (B).surface l
local notation "D" σ:max => descriptor B (hc g n X) l (β X) σ

/-- A pair of cap interiors on the original quotient is properly nested,
    and the native score and original cusp marker of each belongs to the
    respective window. The smaller region is the second waist's cap. -/
def NativeGeometricNestedPair (σ : Window B 2 δ) (scores marks : Set ℝ) : Prop :=
  sourceGeometricCapTest B (hc g n X) l (β X) σ (fun i k =>
    capScore P g n k ((B).curves.length (σ.val i)) ∈ scores ∧ capMark g n k ∈ marks)

/-- The geometric pair gives exactly the recorded original labelled path
    test. Both directions preserve the ordered pair of physical waists. -/
theorem native_geometric_nested_pair_iff (σ : Window B 2 δ) (hg : 1 ≤ g) (scores marks : Set ℝ) :
    NativeGeometricNestedPair A hc W₀ β X σ scores marks ↔
      (fun i => (B).curves.length (σ.val i)) ∈ nativeNestedPairTest P g (D σ) scores marks := by
  have hEuler := source_descriptor_euler B (hc g n X) l (β X) σ
    (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at hEuler
  let Ok (i : Fin 2) (k : ℕ) :=
    capScore P g n k ((B).curves.length (σ.val i)) ∈ scores ∧ capMark g n k ∈ marks
  have hTest : NativeGeometricNestedPair A hc W₀ β X σ scores marks ↔
      ∃ S₀ S₁ : Finset (Fin n), (D σ).PlanarSide 0 S₀ ∧ (D σ).PlanarSide 1 S₁ ∧ S₁ ⊂ S₀ ∧
        Ok 0 S₀.card ∧ Ok 1 S₁.card :=
    source_geometric_cap_test_iff B (hc g n X) l (β X) σ hg hEuler Ok
  rw [hTest]
  constructor
  · rintro ⟨S₀,S₁,hS₀,hS₁,hIncl,h₀,h₁⟩
    exact ⟨S₀,S₁,hS₀,hS₁,hIncl,h₀.1,h₁.1,h₀.2,h₁.2⟩
  · rintro ⟨S₀,S₁,hS₀,hS₁,hIncl,hs₀,hs₁,hm₀,hm₁⟩
    exact ⟨S₀,S₁,hS₀,hS₁,hIncl,⟨hs₀,hm₀⟩,⟨hs₁,hm₁⟩⟩

/-- The physical nested pairs are counted once, by their two waist curves,
    irrespective of the witness used to describe their complementary cap. -/
abbrev NativeGeometricNestedWindows (δ : ℝ) (scores marks : Set ℝ) :=
  {σ : Window B 2 δ // NativeGeometricNestedPair A hc W₀ β X σ scores marks}

variable (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The actual strict containment count in the original bounded-score,
    compact-mark window is Borel on the original WP space and has mean
    O(η). Every literal geometric pair is counted eventually. -/
theorem original_native_geometric_nested_mean_le
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (βg : ∀ g (X : G.Moduli g (ng g) (fun _ => 0)), Fin (ng g) ≃
      ParabolicCuspClass (chosenAmbientWPLift W₀ g (ng g) X).group)
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g (ng g)) (βg g) hs)
    (scores marks : Set ℝ) (hscores : MeasurableSet scores) (W M : ℝ) (hW : 0 ≤ W)
    (hsup : scores ⊆ Iic W) (hmsup : marks ⊆ Iic M) :
    let δ := min 1 (Real.arsinh 1)
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
      Measurable (fun X : G.Moduli g (ng g) (fun _ => 0) =>
        (Fintype.card (NativeGeometricNestedWindows A hc W₀ (βg g) X δ scores marks) : ℝ≥0∞)) ∧
      (∫⁻ X : G.Moduli g (ng g) (fun _ => 0),
        (Fintype.card (NativeGeometricNestedWindows A hc W₀ (βg g) X δ scores marks) : ℝ≥0∞)
          ∂wpProbability G g (ng g)) ≤ ENNReal.ofReal (K * denseEta g (ng g)) ∧
      ∀ (X : G.Moduli g (ng g) (fun _ => 0)) (v : Fin 2 → (A.model g (ng g) X).curves.Primitive),
        (∃ σ : NativeGeometricNestedWindows A hc W₀ (βg g) X δ scores marks, σ.val.val = v) ↔
        ∃ (L : ℝ) (σ : NativeGeometricNestedWindows A hc W₀ (βg g) X L scores marks), σ.val.val = v := by
  intro δ
  obtain ⟨K,hK,hMean⟩ := original_native_marked_cap_nested_mean_le A hc T W₀ Slices MI
    ng hn hsub βg hLabels scores marks hscores W M hW hsup hmsup
  refine ⟨K,hK,?_⟩
  filter_upwards [hMean,eventually_ge_atTop (1 : ℕ)] with g h hg
  have hEq (X : G.Moduli g (ng g) (fun _ => 0)) (L : ℝ) :
      NativeGeometricNestedWindows A hc W₀ (βg g) X L scores marks ≃
        NativeScoreNestedWindows A hc (βg g) X L scores marks :=
    Equiv.subtypeEquivRight (fun σ => native_geometric_nested_pair_iff A hc W₀ (βg g) X σ hg scores marks)
  have hCard (X : G.Moduli g (ng g) (fun _ => 0)) :
      (Fintype.card (NativeGeometricNestedWindows A hc W₀ (βg g) X δ scores marks) : ℝ≥0∞) =
        (Fintype.card (NativeScoreNestedWindows A hc (βg g) X δ scores marks) : ℝ≥0∞) := by
    exact congrArg (fun k : ℕ => (k : ℝ≥0∞)) (Fintype.card_congr (hEq X δ))
  refine ⟨?_,?_,?_⟩
  · rw [funext hCard]
    exact h.1
  · rw [lintegral_congr hCard]
    exact h.2.1
  · intro X v
    have hExists (L : ℝ) :
        (∃ σ : NativeGeometricNestedWindows A hc W₀ (βg g) X L scores marks, σ.val.val = v) ↔
        ∃ σ : NativeScoreNestedWindows A hc (βg g) X L scores marks, σ.val.val = v := by
      constructor
      · rintro ⟨σ,hσ⟩
        exact ⟨⟨σ.val,(native_geometric_nested_pair_iff A hc W₀ (βg g) X σ.val hg scores marks).mp σ.property⟩,hσ⟩
      · rintro ⟨σ,hσ⟩
        exact ⟨⟨σ.val,(native_geometric_nested_pair_iff A hc W₀ (βg g) X σ.val hg scores marks).mpr σ.property⟩,hσ⟩
    exact (hExists δ).trans ((h.2.2 X v).trans (exists_congr fun L => (hExists L).symm))

end WP.V5.Stage1.NestedPlanarOrbits
