import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianHomotopic

/-! A path of projected markings fixing the exact labels throughout the homotopy. -/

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


theorem point_path {s s' : S} (hs : s.1 ∈ Strip) (hs' : s'.1 ∈ Strip)
    (E E' : Ref ≃ₜ M)
    (hm : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (![0, position s, 2] (σ j)))
    (hi : E' (Root) = p∞)
    (hm' : ∀ j : Fin 3, E' (referenceCentre P j.castSucc) = φ (![0, position s', 2] (σ j)))
    (he : ∀ z, E (referenceProjection R z) = φ (shift s (f₀ z)))
    (he' : ∀ z, E' (referenceProjection R z) = φ (shift s' (f₀ z)))
    (p : Path s s') (hp : ∀ t, (p t).1 ∈ Strip)
    (J : unitInterval → ℂ → ℂ)
    (hc : Continuous fun w : unitInterval × ℂ => J w.1 w.2) (h₀ : ∀ z, J 0 z = z)
    (h : ∀ t, ∃ L : M ≃ₜ M, (∀ z, L (φ z) = φ (J t z)) ∧
      (∀ j : Fin 3, L (φ (![0, position s, 2] j)) = φ (![0, position (p t), 2] j))) :
    ∃ U : unitInterval × ℍ → M, Continuous U ∧
      (∀ z, U (0, z) = E' (referenceProjection R z)) ∧
      (∀ z, U (1, z) = φ (J 1 (shift s (f₀ z)))) ∧
      (∀ t (w : Deck R.val) z, U (t, (w : PSL2) • z) = U (t, z)) ∧
      ∀ t z j, U (t, z) ≠ E' (referenceCentre P j) := by
  let v (w : unitInterval × ℍ) := shift s (f₀ w.2)
  let b (w : unitInterval × ℍ) := unshift (p w.1) (J w.1 (v w))
  let U (w : unitInterval × ℍ) := φ (shift s' (b w))
  have hv : Continuous v :=
    (move s hs).continuous.comp ((read_continuous P e H).comp continuous_snd)
  have hb : Continuous b := unshift_continuous (p.continuous.comp continuous_fst)
    (hc.comp (continuous_fst.prodMk hv)) (fun w => hp w.1)
  refine ⟨U,(loc_analytic h₃ B false).continuous.comp ((move s' hs').continuous.comp hb),
    fun z => ?_,fun z => ?_,fun t w z => ?_,fun t z j => ?_⟩
  · simp only [U,b,v,p.source,h₀,unshift_shift hs,he']
  · simp only [U,b,v,p.target,shift_unshift hs']
  · simp only [U,b,v,read_deck]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [hi]
    exact loc_ne h₃ B _
  rw [hm',←(shift_triple hs' (σ k)).1]
  intro heq
  have hb' : b (t,z) = triple (σ k) :=
    (move s' hs').injective (loc_injective h₃ B false heq)
  have hJ := (shift_unshift (hp t) (J t (shift s (f₀ z)))).symm.trans
    ((congrArg (shift (p t)) hb').trans (shift_triple (hp t) (σ k)).1)
  obtain ⟨L,hL,hf⟩ := h t
  apply (reference_range P E _).mpr ⟨z,rfl⟩ k.castSucc
  apply L.injective
  rw [Function.comp_apply,he,hL,hJ,hm,hf]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
