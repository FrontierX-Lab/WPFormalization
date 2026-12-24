import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMirror

/-! Real branch points and the involutive lift of complex conjugation on the marked sphere. -/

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

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val (n + 1))
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last n)

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "M" => Surface h₃ B
local notation "Ref" => CompleteSurface R.val
local notation "φ" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods

theorem integer_frame (D : ReferencePants R P 0) :
    ∃ E : Ref ≃ₜ M, E (Root) = p∞ ∧
      (∀ j : Fin n, E (referenceCentre P j.castSucc) = φ ((j.val : ℂ) + 1)) ∧
      ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x := by
  let _ := reference_compact R
  obtain ⟨e⟩ := punctured_uniformization (Root) (reference_plane P D (Fin.last n))
  obtain ⟨T, _, _⟩ := puncture_extension (Root) p∞ (e.trans (plane h₃ B).symm)
  let _ : ConnectedSpace (M) := T.toHomeomorph.connectedSpace_iff.mp inferInstance
  let _ : Infinite (M) := Infinite.of_injective _ (loc_injective h₃ B false)
  let b : Fin (n + 1) → M := Fin.lastCases (motive := fun _ => M) p∞
    (fun j => φ ((j.val : ℂ) + 1))
  have hb : Injective b := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
    · exact fun _ => rfl
    · simpa only [b, Fin.lastCases_last, Fin.lastCases_castSucc] using
        (fun h => False.elim ((loc_ne h₃ B ((l.val : ℂ) + 1)) h.symm) :
          p∞ = φ ((l.val : ℂ) + 1) → Fin.last n = l.castSucc)
    · simp only [b, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact fun h => False.elim (loc_ne h₃ B _ h)
    · simp only [b, Fin.lastCases_castSucc]
      intro h
      have he := add_right_cancel (loc_injective h₃ B false h)
      exact congrArg Fin.castSucc (Fin.ext (Nat.cast_injective he))
  obtain ⟨f,hf⟩ := match_germs (T ∘ referenceCentre P) b
    (T.injective.comp (referenceCentre_injective P)) hb
  refine ⟨T.toHomeomorph.trans f, ?_, ?_, ?_⟩
  · exact ((hf (Fin.last n)).2).trans (by simp [b])
  · intro j
    exact ((hf j.castSucc).2).trans (by simp [b])
  intro j
  filter_upwards [T.continuous.continuousAt.eventually (hf j).1.1] with y hy
  exact hy.comp y ((T.contMDiff _).of_le (by simp))

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
