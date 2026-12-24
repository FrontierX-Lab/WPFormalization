import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredMoved
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRegularNear

/-! Descent of the centred cuff pairing under pointwise equality in moduli. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

namespace Reflection

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

local notation "B₀" => centredFN (intrinsicFN F) e κ hκ

theorem overlap_patch {A B I : Type} [TopologicalSpace A] [BaireSpace A]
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

variable (h : CuffReversal D e) (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (hn : 0 < n) (R : ∀ i, Cut D i)
    (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b) (hc : ∀ i, (ends (R i)).length = n)

include C h he hn R hp hc in
theorem centred_unique [Countable (MappingClass P M)] (i : Fin d₀)
    (hu : Regular u x) (hu' : Regular u' x)
    (hm : ∀ᶠ z in 𝓝 x, forgetMarking P L (toMarkedClass (u z)) =
      forgetMarking P L (toMarkedClass (u' z))) (v w : V) :
    cuffPairing (B₀) (Z₀) x v w =
      cuffPairing (B₀) (toMarkedClass ∘ u') x v w := by
  have : T2Space (MarkedClass P L) := F.chart.isEmbedding.t2Space
  let f (b : MappingClass P M) := BorderedWP.move P L C b ∘ (Z₀)
  let q := BorderedWP.toMarkedClass ∘ u'
  let p (z : V) := Regular u z ∧
    cuffPairing (B₀) (Z₀) z v w ≠ cuffPairing (B₀) q z v w
  by_contra hne
  have hk := ((centred_continuous F e κ hκ h (represented_raw hu) v w).sub
    (centred_continuous F e κ hκ h (represented_raw hu') v w)).eventually_ne
      (sub_ne_zero.mpr hne)
  have hl : ∀ᶠ z in 𝓝 x, p z ∧ ContinuousAt q z ∧
      (∀ b, ContinuousAt (f b) z) ∧ ∃ b, f b z = q z := by
    filter_upwards [regular_near hu, regular_near hu', hm, hk] with z hz hg hy ht
    exact ⟨⟨hz, sub_ne_zero.mp ht⟩, (represented_raw hg).continuous,
      fun b => ((represented_raw hz).move C b).continuous, (C.orbit_fibres _ _).mp hy⟩
  obtain ⟨y, ⟨hy, hy'⟩, b, hg⟩ := overlap_patch hl
  have h₁ := centred_surface F e κ hκ h he hn R hp hc (j := i) hy v w
  have h₂ := centred_moved F C e κ hκ h he hn R hp hc i hy b v w
  exact hy' (h₁.trans (h₂.symm.trans (cuff_germ (B₀) hg v w)))

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
