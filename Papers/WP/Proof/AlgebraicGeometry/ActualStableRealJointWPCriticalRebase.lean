import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalSard

/-! Local uniformizations give regular coordinates simultaneously in every marking. -/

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
    (R : ∀ i, Cut D i)
    (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b) (hc : ∀ i, (ends (R i)).length = n)

theorem rebased_coords (q : X₀) :
    coords (sectionFN F (mid_section (intrinsicFN F) e κ hκ)) q = coords (B₀) q := by
  apply (split g n).injective
  apply Prod.ext
  · funext i
    rw [coords_cuff,coords_cuff]
  simp only [coords,MeasurableEquiv.apply_symm_apply]
  exact centred_rebase F e κ hκ q

include h he hp hc in
theorem all_sites [Countable (MappingClass P M)] (j : Fin d₀) (J : Identification g C) (α
  : Idx → V → Alt d₀ 2) :
    (∀ i, ∀ x ∈ smoothOpen hr i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r = forgetMarking P L
        (toMarkedClass (f z))) ∧
      ∀ v w, α i x ![v, w] =
        surfaceFunctional hf
          (R j) (fun a ha => (hp j a ha).peripheral) w v) →
      CuffSites (hr := hr) (sectionFN F (mid_section (intrinsicFN F) e κ hκ)) C J α := by
  intro hread i x hx
  obtain ⟨f,hf,ht,_⟩ := hread i x hx
  refine ⟨BorderedWP.toMarkedClass ∘ f, (represented_raw hf).continuous, ?_⟩
  filter_upwards [regular_near hf, ht.eventually_nhds, (smooth_open hr i).eventually_mem hx]
    with y hy ht' hs
  refine ⟨ht'.self_of_nhds,fun b => ⟨?_,fun v w => ?_⟩⟩
  · have ht := centred_represented F e κ hκ h ((represented_raw hy).move C b)
    exact ht.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      rebased_coords F e κ hκ (BorderedWP.move P L C b (toMarkedClass (f z))))
  obtain ⟨r,hu,hu',hm⟩ := hread i y hs
  have hz : ∀ᶠ z in 𝓝 y, forgetMarking P L (toMarkedClass (r z)) =
      forgetMarking P L (toMarkedClass (f z)) := by
    filter_upwards [hu',ht'] with z hz hz'
    obtain ⟨_, h₁⟩ := hz
    obtain ⟨_, h₂⟩ := hz'
    exact h₁.symm.trans h₂
  rw [hm, centred_cuff]
  exact (all_surface F e κ hκ h he R hp hc (j := j) hu v w).symm.trans
    ((all_unique F C e κ hκ h he R hp hc j hu hy hz v w).trans
      ((all_surface F e κ hκ h he R hp hc (j := j) hy v w).trans
        (all_moved F C e κ hκ h he R hp hc j hy b v w).symm))

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
