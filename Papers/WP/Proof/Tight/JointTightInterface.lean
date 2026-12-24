import Papers.WP.Proof.Tight.JointTightDictionary
import Papers.WP.Proof.Tight.JointTightSeparation
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledOrbitMembership

/-! The registered count without BZ or MI, whenever the abstract notion
of a separating tuple entails geometric disconnection for the
corresponding simple cycles on the original marked surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightInterface
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "KChild" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (KChild c).referencePeripheral

open TightMark

open WP.V5.Stage1.TrueCutRecording WP.V5.SourceCuspLabels
local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "U₀" => actualWPAmbientRealizationOfCohomologicalComparison (I₀) (h₀)
local notation "hU" => actual_wp_ambient_complete_of_cohomological_comparison (I₀) (h₀)
local notation "Y₀" => actualWPModuli g n (A₀)

open TightDictionary TightPattern WP.Tight.SpectrumTupleExtensions
open TightConnected TightSeparating Filter Finset
open scoped _root_.Topology
universe z
variable {Q : TightGeodesicGeometry jointGeometry jointTightRegions (H₀)}
  (A : TightMulticurveTopology.{0, 0, 0, z} jointGeometry jointTightRegions (H₀) Q)
local notation "T₀" => actualCanonicalWPMulticurveTopology (I₀) (h₀)
local notation "Z₀" => TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)
local notation "Y" X:max => tightCuspSurface jointGeometry X
local notation "hsurface" X:max => (wpSlice_admissible (Y X)).1

def tuple (X : Z₀) (γ : Fin k → Curve Q X) (hu : Q.GoodTuple γ) : Fin k → Cycles (Y X) :=
  fun i => TightDictionary.read Q X ⟨γ i, (hu.2.1 i).2.2.1⟩

def Geometric (k : ℕ) : Prop :=
  ∀ g n, ∀ X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0),
    ∀ γ : Fin k → Curve Q X, ∀ hu : Q.GoodTuple γ,
      A.Separating γ → Disconnects (hsurface X) (tuple X γ hu)

lemma tuple_injective (X : Z₀) (γ : Fin k → Curve Q X) (hu : Q.GoodTuple γ) :
    Injective (tuple X γ hu) :=
  fun _ _ he => hu.1 (congrArg Subtype.val (read_injective Q X he))

lemma tuple_minima (X : Z₀) (γ : Fin k → Curve Q X) (hu : Q.GoodTuple γ)
    (L : ℝ) (hL : ∀ i, Q.length (γ i) ≤ L) :
    Minima (marking g n (A₀) (Y X)) L (tuple X γ hu) := by
  intro i
  let b : Simple Q X := ⟨γ i, (hu.2.1 i).2.2.1⟩
  refine ⟨(read_length Q X b).trans_le (hL i), ?_⟩
  intro c hc hne he
  obtain ⟨a, ha⟩ := TightDictionary.complete Q X c hc
  apply lt_of_not_ge
  intro hr
  rw [← ha] at he hr
  have hm : Q.cap a.val = Q.cap b.val := (read_cap Q X a b).mp he
  have hh : Q.length a.val ≤ Q.length b.val :=
    (read_length Q X a).symm.trans_le (hr.trans_eq (read_length Q X b))
  have hd : a = b := Subtype.ext ((hu.2.1 i).2.1.2 _ hm hh)
  exact hne (ha.symm.trans (congrArg (TightDictionary.read Q X) hd))

theorem lower (hA : Geometric A k) (X : Z₀) (L : ℝ) :
    (tightSeparatingCount Q A k L X : ℝ≥0∞) ≤ TightSpace.count g n k L (Y X) := by
  classical
  let ι := {γ : Fin k → Curve Q X // SeparatingTuple Q A X k L γ}
  let _ : Finite ι := finite_separating_tuples Q A X k L
  let _ : Fintype ι := Fintype.ofFinite ι
  let c : ι → Fin k → Cycles (Y X) := fun a => tuple X a.val a.property.1
  let q := marking g n (A₀) (Y X)
  have hw (a : ι) : Minima q L (c a) :=
    tuple_minima X a.val a.property.1 L a.property.2.2
  have he (a : ι) : Essential (c a) := by
    apply TightNative.essential q L _ (tuple_injective X _ a.property.1) _ (hw a)
    intro i
    let b : Simple Q X := ⟨a.val i, (a.property.1.2.1 i).2.2.1⟩
    exact mt (read_null Q X b).mp (a.property.1.2.1 i).2.1.1
  let e : ι → TightSpace.Cuts (hsurface X) k := fun a =>
    ⟨c a, he a, hA g n X _ a.property.1 a.property.2.1⟩
  have hi : Injective e := by
    intro a b hab
    apply Subtype.ext
    funext i
    have hc : c a i = c b i := congrFun (congrArg Subtype.val hab) i
    exact congrArg Subtype.val (read_injective Q X hc)
  let f : TightSpace.Cuts (hsurface X) k → ℝ≥0∞ := fun a => TightSurvey.flag a.val L q
  have hf (a : ι) : f (e a) = 1 :=
    indicator_of_mem (show q ∈ {p | Minima p L (c a)} from hw a) _
  have hh := ENNReal.tsum_comp_le_tsum_of_injective hi f
  simp_rw [hf] at hh
  rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card] at hh
  exact hh

theorem normalized (hA : Geometric A k) (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (L : ℝ) :
    (∫⁻ X, (actualTightSeparatingCount Q A k L X : ℝ≥0∞) ∂wpProbability jointGeometry g n) ≤
      TightRawIntegral.normalized (T₀) g n k L := by
  refine le_trans ?_ (TightSpace.normalized g hg n k L)
  apply lintegral_mono
  intro x
  have hh := lower A hA ((tightCuspMeasurableEquiv jointGeometry g n).symm x) L
  rw [← tightCuspMeasurableEquiv_apply, MeasurableEquiv.apply_symm_apply] at hh
  exact hh

theorem source_scales (k : ℕ) (hA : Geometric A k) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (actualTightSeparatingCount Q A k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount Q A k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  TightRawScales.source_scales (T₀) k (fun g n U => ∫⁻ X,
    (actualTightSeparatingCount Q A k U X : ℝ≥0∞) ∂wpProbability jointGeometry g n)
      (normalized A hA) L hL

/-- Filling the cusps keeps the exact connected components of the complement.
No stability requirement is imposed on this topological identity. -/
theorem components {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (u : Fin k → PSLAxis R.val) (hu : IsSimpleCut R.val u) :
    (RawCuts.filled (CuspAdapted.diagram l P u hu)).components =
      Nat.card (ConnectedComponents (FiniteCut.GlobalFactory.complement l.group
        (orderedCut l.group (prescribedNativeTuple R.val l u)))) := rfl

local notation "KRef" => classicalLift (Deck (R₀).val) (R₀).val.property.2

/-- Here the abstract orbit is compared to an actual disconnected cut graph,
retaining all of its ordered slots and its filled component labels. -/
theorem disconnects_of_filled (γ : Fin k → Cycle (P₀)) (d : MulticurveCutData 0 k)
    (hd : 2 ≤ d.components)
    (he :
      let _ : DiscreteTopology (KRef).group :=
        classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
      let _ : IsCancelSMul (KRef).group ℍ :=
        classicalLift_free (Deck (R₀).val) (R₀).val.property.2
      ∃ (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u),
        (∀ i, referenceWordClass (u i).deck = code (γ i)) ∧
        Nonempty ((RawCuts.filled (CuspAdapted.diagram (KRef) (P₀) u hu)).Isomorphism d)) :
    Disconnects hg γ := by
  let _ : DiscreteTopology (KRef).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (KRef).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨u, hu, hw, ⟨I⟩⟩ := he
  refine ⟨u, hu, hw, ?_⟩
  have heq : (RawCuts.filled (CuspAdapted.diagram (KRef) (P₀) u hu)).components =
      d.components := by simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
  exact hd.trans heq.ge

end WP.V5.GenuineChildCut.TightInterface
end
