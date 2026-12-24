import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalMirror

/-! Regular sheets and almost-everywhere regular fibres of the actual moduli projection. -/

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


open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "dₙ" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)

theorem uniformized_regular
    (ha : Surface.AlgebraizesSurfaces h) (hm : Surface.AlgebraicMaps h)
    (j : Fin dₙ) (R : Cut (Dₙ) j) (hp : ∀ a ∈ ends R, ForwardEnd (Pₙ) a)
    (hl : (ends R).length = n) (α : Iₙ → V → Alt dₙ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen h i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection,
        Surface.UniformizedBy h (Yₙ i z) (f z)) ∧
      ∀ v w, α i x ![v, w] =
        -surfaceFunctional hf R (fun a ha => (hp a ha).peripheral) w v)
    (hα : ∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (α i x)) :
    ∃ (σ : PositiveInternalCuffLengths g n → BorderedWP.MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)),
      CuffPullback (hr := h) (sectionFN (Fₙ) hσ) J α ∧
      J.GoodFibres h (sectionFN (Fₙ) hσ) α ∧ J.RegularLoci h (sectionFN (Fₙ) hσ) α := by
  let _ := actual_marking_countable h
  let U := Surface.uniformizes h
  let J := Surface.orbitIdentification h U ha hm
  obtain ⟨J',σ,hσ,hJ⟩ := mirror_sites (Fₙ) (Cₙ) (actualWPPeripheral_positive _ _ _)
    j R hp hl J α (by
      intro i x hx
      obtain ⟨f,hf,ht,hh⟩ := hread i x hx
      refine ⟨f,hf,?_,hh⟩
      filter_upwards [ht] with z hz
      obtain ⟨hs,hu⟩ := hz
      exact ⟨hs,Surface.UniformizedBy.unique h _ (f z) (U (Yₙ i z)).choose_spec hu⟩)
  exact ⟨σ,hσ,J',sites_pullback (hr := h) _ _ _ _ hJ,
    critical_free (hr := h) _ _ _ _ hJ hα, regular_packet (hr := h) _ _ _ _ hJ hα⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
