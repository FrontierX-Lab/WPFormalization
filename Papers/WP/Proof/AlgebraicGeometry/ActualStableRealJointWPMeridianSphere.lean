import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianWaist

/-! The actual four-cusp reference with a round waist and analytic germs at all four marks. -/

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

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "M" => Surface h₃ B
local notation "Ref" => CompleteSurface R.val
local notation "φ" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0

theorem frame (e : Base ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)
    (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K) (hh : EqOn H id Kᶜ)
    {q : Fin 3 → ℂ}
    (hm : ∀ i, ∀ᶠ z in 𝓝 (e (label P i)), H z = q i + (z - e (label P i))) :
    ∃ E : Ref ≃ₜ M, E (Root) = p∞ ∧ (∀ x : Base, E x = φ (H (e x))) ∧
      (∀ i : Fin 3, E (referenceCentre P i.castSucc) = φ (q i)) ∧
      ∀ j, ∀ᶠ w in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w := by
  let _ := reference_compact R
  obtain ⟨T,hT,ht⟩ := puncture_extension (Root) p∞ (e.trans (plane h₃ B).symm)
  obtain ⟨J,hJ,hj⟩ := extend_plane h₃ B B H
  let E := T.toHomeomorph.trans J
  have he (x : Base) : E x = φ (H (e x)) := by
    change J (T x) = _
    rw [ht]
    exact hj (e x)
  have hc' (i : Fin 3) : E (referenceCentre P i.castSucc) = φ (q i) := by
    have hi := he (label P i)
    rw [(hm i).self_of_nhds, sub_self, add_zero] at hi
    exact hi
  refine ⟨E,(congrArg J hT).trans hJ,he,hc',fun j => ?_⟩
  have hg : ∀ᶠ x in 𝓝 (T (referenceCentre P j)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J x := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hT]
      exact infinity_germ h₃ B B J H hj hJ K hc (fun _ h => hh h)
    · have hv : T (referenceCentre P i.castSucc) = φ (e (label P i)) := ht (label P i)
      rw [hv]
      apply translation_germ h₃ B B J H hj _ (q i - e (label P i))
      filter_upwards [hm i] with z hz
      rw [hz]
      abel
  filter_upwards [T.continuous.continuousAt.eventually hg] with x hx
  exact hx.comp x ((T.contMDiff _).of_le (by simp))

theorem reference_waist (D : ReferencePants R P 0) (j : Fin (WP.dimension 0 4)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (E : Ref ≃ₜ M) (ρ : Circle ≃ₜ Circle),
      E (Root) = p∞ ∧ (∀ i : Fin 3, E (referenceCentre P i.castSucc) = φ (triple (σ i))) ∧
      (∀ k, ∀ᶠ w in 𝓝 (referenceCentre P k), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w) ∧
      ∀ t : unitInterval, E (referenceProjection R
        ((D.axis j).axis (t.val * (D.axis j).period))) = φ (ρ (circleParam t.val)) := by
  let _ := reference_compact R
  obtain ⟨e⟩ := punctured_uniformization (Root) (reference_plane P D (Fin.last 3))
  obtain ⟨σ,H,K,ρ,hK,hH,hρ,hm⟩ := round_waist P e.toHomeomorph (D.axis j) (D.simple j)
  obtain ⟨E,hi,he,hf,hg⟩ := frame P B e H hK hH (q := triple ∘ σ) hm
  refine ⟨σ,E,ρ,hi,hf,hg,fun t => ?_⟩
  exact (he (ordinary P _)).trans (congrArg φ (hρ t))

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
