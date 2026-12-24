import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSinglePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleRegular
import Mathlib.Topology.Baire.Lemmas

/-! Local uniqueness of the pulled-back one-cuff pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {M₀ : WPSource.GeometricMarkingGroup (actualWPPeripheral g n hr)}
  (C₀ : BorderedWP.InversePrecompositionAction (actualWPPeripheral g n hr) L M₀)


private theorem countable_patch {A B I : Type} [TopologicalSpace A] [BaireSpace A]
    [TopologicalSpace B] [T2Space B] [Countable I] [Nonempty I]
    {f : I → A → B} {g : A → B} {x : A} {p : A → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y ∧ ContinuousAt g y ∧ (∀ i, ContinuousAt (f i) y) ∧
      ∃ i, f i y = g y) :
    ∃ y, p y ∧ ∃ i, f i =ᶠ[𝓝 y] g := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp h
  let S (i : I) : Set A := {y | y ∈ U → f i y = g y}
  have hc (i : I) : IsClosed (S i) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    change ¬ (y ∈ U → f i y = g y) at hy
    push Not at hy
    have ht := hU hy.1
    have hd : IsOpen {b : B × B | b.1 ≠ b.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hk := ((ht.2.2.1 i).prodMk_nhds ht.2.1).eventually
      (hd.eventually_mem (x := (f i y, g y)) hy.2)
    filter_upwards [ho.eventually_mem hy.1, hk] with z hz hk'
    exact fun he => hk' (he hz)
  have hu : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ U
    · obtain ⟨i, hi⟩ := (hU hy).2.2.2
      exact mem_iUnion.mpr ⟨i, fun _ => hi⟩
    exact mem_iUnion.mpr ⟨Classical.arbitrary I, fun h' => (hy h').elim⟩
  obtain ⟨y, hy, hi⟩ :=
    (dense_iUnion_interior_of_closed hc hu).inter_open_nonempty U ho ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hi
  refine ⟨y, (hU hy).1, i, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi, ho.eventually_mem hy] with z hz hz'
  exact hz hz'

theorem cuff_continuous (h : Represented m x) (v w : V) :
    ContinuousAt (fun z => cuffPairing (intrinsicFN F) m z v w) x := by
  have ht := (smooth_parameters _ (intrinsic_regular F h)).2
  unfold ContinuousAt cuffPairing angleVelocity dir
  refine tendsto_finsetSum _ fun i _ => ?_
  have h₁ := (ht i).1.continuousAt_fderiv one_ne_zero
  have h₂ := (ht i).2.continuousAt_fderiv one_ne_zero
  exact ((h₁.clm_apply (continuousAt_const (y := v))).mul
    (h₂.clm_apply (continuousAt_const (y := w)))).sub
      ((h₁.clm_apply (continuousAt_const (y := w))).mul
        (h₂.clm_apply (continuousAt_const (y := v))))

local notation "A₀" => actualGeometricMarkingGroup (P₀)
local notation "H₀" => MappingClass (P₀) (A₀)

theorem actual_marking_countable (hr : 2 < 2 * g + n) :
    Countable (MappingClass (actualWPPeripheral g n hr)
      (actualGeometricMarkingGroup (actualWPPeripheral g n hr))) := by
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let T := actualBorderedInversePrecompositionAction P 0 M
  let B := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n hr 0 (fun _ => le_rfl)
  let : MulAction (MappingClass P M) (BorderedWP.MarkedClass P 0) := T.action
  let : SecondCountableTopology (BorderedWP.MarkedClass P 0) :=
    B.chart.isEmbedding.secondCountableTopology
  let : Finite (actualStabilizer P 0 T (O.centre 0)) := O.stabilizer_finite 0
  exact orbitChart_group_countable T.continuous (O.domain 0) (O.domain_open 0)
    ⟨O.centre 0, O.centre_mem 0⟩ _ (O.invariant 0) (O.separated 0)

theorem single_cuff_unique {q q' : V → BorderedWP.MarkedClass (P₀) L} (hd : d₀ = 1)
    (h : ∀ᶠ z in 𝓝 x, Represented q z ∧ Represented q' z ∧
      BorderedWP.forgetMarking (P₀) L (q z) = BorderedWP.forgetMarking (P₀) L (q' z))
    (v w : V) :
    cuffPairing (intrinsicFN F₀) q x v w = cuffPairing (intrinsicFN F₀) q' x v w := by
  have : Countable (H₀) := actual_marking_countable hr
  have : T2Space (BorderedWP.MarkedClass (P₀) L) := F₀.chart.isEmbedding.t2Space
  let A := actualBorderedInversePrecompositionAction (P₀) L (A₀)
  let f (b : H₀) := BorderedWP.move (P₀) L A b ∘ q
  let p (z : V) := Represented q z ∧
    cuffPairing (intrinsicFN F₀) q z v w ≠ cuffPairing (intrinsicFN F₀) q' z v w
  by_contra hne
  have hk := ((cuff_continuous F₀ h.self_of_nhds.1 v w).sub
    (cuff_continuous F₀ h.self_of_nhds.2.1 v w)).eventually_ne (sub_ne_zero.mpr hne)
  have hu : ∀ᶠ z in 𝓝 x, p z ∧ ContinuousAt q' z ∧
      (∀ b, ContinuousAt (f b) z) ∧ ∃ b, f b z = q' z := by
    filter_upwards [h, hk] with z hz ht
    exact ⟨⟨hz.1, sub_ne_zero.mp ht⟩, hz.2.1.continuous,
      fun b => (hz.1.move A b).continuous, (A.orbit_fibres _ _).mp hz.2.2⟩
  obtain ⟨y, ⟨hy, hy'⟩, b, he⟩ := countable_patch hu
  have hd' := single_cuff_invariant F₀ A hd hy b v w
  rw [cuff_zero_origin] at hd'
  exact hy' (hd'.symm.trans (cuff_germ (intrinsicFN F₀) he v w))

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
