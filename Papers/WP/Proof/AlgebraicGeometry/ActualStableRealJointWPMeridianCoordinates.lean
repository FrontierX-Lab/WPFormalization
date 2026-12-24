import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianFine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTurn

/-! The four-point meridian with C¹ coordinates, modulus estimate and signed full turn. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "M" => Surface h₃ B
local notation "Ref" => CompleteSurface R.val
local notation "φ" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0

open WP.Topology.PlanarJordanBridge
local notation "Strip" => Ioo (0 : ℝ) (3 / 4)
local notation "S" => (ℝ × ℝ)
variable {r t : ℝ}

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0
local notation "f₀" => planeRead P e H
variable (σ : Equiv.Perm (Fin 3))

variable {D : ReferencePants R P 0} (F : ClassicalFNCoordinates D 0)
    (i : Fin (WP.dimension 0 4)) (ρ : Circle ≃ₜ Circle)
local notation "a₀" => D.axis i

theorem annular_coordinates :
    ∃ (π₀ : Equiv.Perm (Fin 3)) (q : S → Raw),
      (∀ z ∈ Ioc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 1 (coords (intrinsicFN F) ∘ toMarkedClass ∘ q) z ∧
        cuff D i (toMarkedClass (q z)) ≤ annulusPeriod z.1 2 ∧
        ∃ K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (q z)),
          (∀ j : Fin 3, K (φ (![0, position z, 2] (π₀ j))) = markedCentre (q z) j.castSucc) ∧
            K p∞ = markedCentre (q z) (Fin.last 3)) ∧
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
        let L z := cuff D i (toMarkedClass (q z))
        let T z := raw (intrinsicFN F) (toMarkedClass (q z)) i
        L (r, 1) = L (r, 0) ∧ T (r, 1) = T (r, 0) - L (r, 0) := by
  let _ := reference_compact R
  obtain ⟨e⟩ := punctured_uniformization (Root) (reference_plane P D (Fin.last 3))
  obtain ⟨σ,H,K,ρ,hK,hH,hρ,hm⟩ := round_waist P e.toHomeomorph (D.axis i) (D.simple i)
  have exists_all (s : S) : ∃ (E : Ref ≃ₜ M) (u : Raw), s.1 ∈ Strip →
      E (Root) = p∞ ∧
      (∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (![0, position s, 2] (σ j))) ∧
      (∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) ∧
      (∀ z, E (referenceProjection R z) = φ (shift s (planeRead P e H z))) ∧
        Developed P E u := by
    by_cases hs : s.1 ∈ Strip
    · obtain ⟨E,u,h⟩ := deformed P e H B σ hK hH hm s hs
      exact ⟨E,u,fun _ => h⟩
    obtain ⟨E,u,_⟩ := deformed P e H B σ hK hH hm (1/2,0) (by norm_num)
    exact ⟨E,u,fun h => (hs h).elim⟩
  choose E q h using exists_all
  have hstrip {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1/2)) : r ∈ Strip :=
    ⟨hr.1,hr.2.trans_lt (by norm_num)⟩
  refine ⟨σ,q,fun z hz => ?_,fun r hr => ?_⟩
  · have hs : z.1 ∈ Strip := hstrip hz.1
    obtain ⟨hi,hM,_,he,hu⟩ := h z hs
    exact ⟨coordinates_smooth P e H B σ F E q h hs,
      bound_marks P e H B σ F i ρ hρ hs (E z) (q z) hi hM he hu⟩
  obtain ⟨hi,hM,_,he,hu⟩ := h (r,0) (hstrip hr)
  obtain ⟨_,_,_,he',hv⟩ := h (r,1) (hstrip hr)
  exact first_last P e H B σ F i ρ hK hH hρ (hstrip hr) _ _ _ _ hi hM he he' hu hv

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
