import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMirrorPatch

/-! Recover actual return words for the doubly reflected holomorphic disk. -/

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

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Reflection Developing.Mirror
local notation "J₀" => Fin (WP.dimension g (n + 1))
variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

include he hk in
theorem mirrored_transfer (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (σ : Raw) (a : ℝ) (hσ : toMarkedClass (κ σ) =
      pairTurn h₁ 0 t.succ a (toMarkedClass (κ ρ)))
    {K : Set ℍ} {r δ : ℝ} (hr : r ∈ Ioo 0 1) (hK : K ⊆ readSet r)
    (ho : ∀ z ∈ readSet r, oldChart h f z ≠ omittedMark h B)
    (hd : 0 < δ) (hgap : CentreGap h τ (readSet r) δ)
    (hv : pairMoment 0 t.succ (toModuli (κ ρ)) < min (δ ^ 2 / 2) (turnRadius ^ 2 / 2)) :
    Transferable h B e f σ K := by
  have hp : (0 : Fin (n + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
  obtain ⟨D, i, ⟨F⟩, hi, hl⟩ := active_frame h₁ hs hp (toMarkedClass (κ ρ))
    (lt_min_iff.mp hv).2
  rw [pairTurn_eq h₁ hs F hi _ hl] at hσ
  have heq : cuff D i (toMarkedClass (κ ρ)) = physicalLength ((κ ρ).val.hom (D.axis i).deck) :=
    (Origin.chart_length F (toMarkedClass (κ ρ)) i).symm.trans (F.actualLength (κ ρ) i)
  have hshort : physicalLength ((κ ρ).val.hom (D.axis i).deck) < δ := by
    have hb := (active_read h₁ hs F hi (toMarkedClass (κ ρ)) hl).1
    rw [BorderedWP.forgetMarking_rep, heq] at hb
    nlinarith [(lt_min_iff.mp hv).1]
  obtain ⟨b, hb, hb'⟩ := hi
  obtain ⟨W, hW⟩ := restore_disk h B e f hr ho
  have ha : ∀ z ∈ W '' readSet r, ∀ d : β, physicalLength ((κ ρ).val.hom (D.axis i).deck) <
      dist (ρ.val.hom d • z) (ρ.val.hom (s (D.axis i).deck) • ρ.val.hom d • z) := by
    rintro _ ⟨z, hz, rfl⟩ d
    apply hshort.trans_le
    rw [hb', map_mul]
    exact gap_at_restore h B e f hgap t _ _
      (signed_label h s he 0 _ ⟨1, Or.inl (by simp)⟩)
      (signed_label h s he t.succ b hb) hz (hW z hz).2 d
  have hc : ContinuousOn W (readSet r) := fun z hz =>
    (hW z hz).1.continuousAt.continuousWithinAt
  have hn : (W '' readSet r).Nonempty := by
    rw [← radialHalf_range hr]
    exact (Set.range_nonempty _).image _
  obtain ⟨k, hg, hg'⟩ := mirrored_patch h s κ hk F i ρ σ
    ((readSet_connected hr).image W hc) hn ha a hσ
  refine ⟨r, W, fun z => k • W z, hr, hK, fun z hz => ⟨(hW z hz).1,
    (hg _).comp z (hW z hz).1, (hW z hz).2⟩, fun z hz w hw d hd => ?_⟩
  have ht := hg' d (W z) (mem_image_of_mem W hz) (hd.symm ▸ mem_image_of_mem W hw)
  rw [ht, mul_smul, inv_smul_smul, mul_smul, hd]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
