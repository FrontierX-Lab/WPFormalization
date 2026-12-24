import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredRebase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffClass

/-! Pointwise regular uniformizations give one marked cuff chart. -/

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

variable (h : CuffReversal D e) (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (hn : 0 < n) (R : ∀ i, Cut D i)
    (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b) (hc : ∀ i, (ends (R i)).length = n)

include h he hn hp hc in
theorem centred_pullback [Countable (MappingClass P M)] (j : Fin d₀) (J : Identification g C) (α
  : Idx → V → Alt d₀ 2) :
    (∀ i, ∀ x ∈ smoothOpen hr i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r = forgetMarking P L
        (toMarkedClass (f z))) ∧
      ∀ v w, α i x ![v, w] =
        surfaceFunctional hf
          (R j) (fun a ha => (hp j a ha).peripheral) w v) →
      CuffPullback (hr := hr) (sectionFN F (mid_section (intrinsicFN F) e κ hκ)) J α := by
  intro hread i x hx
  obtain ⟨f,hf,ht,_⟩ := hread i x hx
  refine ⟨BorderedWP.toMarkedClass ∘ f, (represented_raw hf).continuous, ht, fun b => ?_⟩
  filter_upwards [regular_near hf, ht.eventually_nhds, (smooth_open hr i).eventually_mem hx]
    with y hy ht' hs v w
  obtain ⟨r,hu,hu',hm⟩ := hread i y hs
  have hz : ∀ᶠ z in 𝓝 y, forgetMarking P L (toMarkedClass (r z)) =
      forgetMarking P L (toMarkedClass (f z)) := by
    filter_upwards [hu',ht'] with z hz hz'
    obtain ⟨_, h₁⟩ := hz
    obtain ⟨_, h₂⟩ := hz'
    exact h₁.symm.trans h₂
  rw [hm, centred_cuff]
  exact (centred_surface F e κ hκ h he hn R hp hc (j := j) hu v w).symm.trans
    ((centred_unique F C e κ hκ h he hn R hp hc j hu hy hz v w).trans
      ((centred_surface F e κ hκ h he hn R hp hc (j := j) hy v w).trans
        (centred_moved F C e κ hκ h he hn R hp hc j hy b v w).symm))

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
