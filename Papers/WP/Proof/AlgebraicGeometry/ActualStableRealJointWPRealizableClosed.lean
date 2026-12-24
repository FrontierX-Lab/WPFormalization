import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSubnet

/-! Smooth limits and continuous uniformization close the algebraic locus under nondegeneration. -/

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

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)


theorem isClosed_realizable_of_nondegeneration
    (hn : ∀ (i : Iₙ) {I : Type} (l : Ultrafilter I) (u : I → V) {x : V},
      complexify d₀ x ∈ (domains h i).coordinates.domain → Tendsto u (l : Filter I) (𝓝 x) →
      ∀ (r : I → Raw) {r₀ : Raw}, Tendsto r (l : Filter I) (𝓝 r₀) →
      (∀ᶠ j in (l : Filter I), ∃ (hs : u j ∈ smoothOpen h i),
        @UniformizedBy g n h (Yₙ i(u j)) hs.2 (r j)) →
      Smooth (Yₙ i x).prestable.projection)
    (hread : ∀ i, ∀ x ∈ smoothOpen h i, ∃ f : V → Raw, ContinuousAt f x ∧
      ∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection, UniformizedBy h (Yₙ i z) (f z)) :
    IsClosed {r | Realizable h r} := by
  apply isClosed_iff_ultrafilter.mpr
  intro r l hl ht
  have hr : Tendsto id (l : Filter Raw) (𝓝 r) := hl
  obtain ⟨i,u,x,hx,hu,he⟩ := realizable_subnet h l id ht
  have hs := hn i l u hx hu id hr he
  obtain ⟨f,hf,hf'⟩ := hread i x ⟨hx,hs⟩
  have hm := hf'.self_of_nhds
  apply Realizable.change h (r := f x) ⟨_,hs,hm.choose_spec⟩
  apply moduli_limits h l (hf.tendsto.comp hu) hr
  filter_upwards [hu.eventually hf',he] with j hj he'
  obtain ⟨_,hh⟩ := hj
  obtain ⟨_,hh'⟩ := he'
  exact UniformizedBy.unique h _ _ hh hh'

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
