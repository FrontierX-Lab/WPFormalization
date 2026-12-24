import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTurn

/-! An involution of the filled marking lifts to an involution on the actual deck group. -/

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

open WP.Geometry.HyperbolicModel
local notation "Word" => Deck R.val

theorem common_projection {x y : ℍ} (h : referenceProjection R x = referenceProjection R y) :
    ∃ d : Word, (d : PSL2) • x = y := by
  have he := (oldPoint_isOpenEmbedding Δ₀).injective h
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Δ₀ _ _).mp he
  refine ⟨(L₀).equivalence d,?_⟩
  rw [lift_action R.val L₀ d]
  exact hd

theorem involutive_deck
    (E : Ref ≃ₜ M) (J : M ≃ₜ M) (L : ℍ ≃ₜ ℍ)
    (hl : ∀ z, E (referenceProjection R (L z)) = J (E (referenceProjection R z)))
    (h₂ : Involutive L) :
    ∃ e : MulAut (Deck R.val), Involutive e ∧
      ∀ (d : Word) z, L ((d : PSL2) • z) = (e d : PSL2) • L z := by
  have hd (w : Word) : ∃ d : Word, ∀ z, L ((w : PSL2) • z) = (d : PSL2) • L z := by
    have hj (z) : referenceProjection R (L z) = referenceProjection R (L ((w : PSL2) • z)) := by
      apply E.injective
      rw [hl,hl,projection_deck]
    obtain ⟨d,he⟩ := common_projection (hj UpperHalfPlane.I)
    refine ⟨d,fun z => congrFun ((reference_cover R E).eq_of_comp_eq
      (L.continuous.comp (isometry_smul ℍ (w : PSL2)).continuous)
      ((isometry_smul ℍ (d : PSL2)).continuous.comp L.continuous) ?_ UpperHalfPlane.I he.symm) z⟩
    funext x
    apply Subtype.ext
    change E (referenceProjection R (L ((w : PSL2) • x))) =
      E (referenceProjection R ((d : PSL2) • L x))
    rw [projection_deck,←hj]
  choose e he using hd
  have unique (a b : Word) (h : ∀ z : ℍ, (a : PSL2) • z = (b : PSL2) • z) : a = b := by
    apply Subtype.ext
    exact WP.V5.IntrinsicLift.psl_eq_of_agree_open _ _ univ isOpen_univ univ_nonempty
      (fun z _ => h z)
  have inv : Involutive e := by
    intro d
    apply unique
    intro z
    rw [←h₂ z,←he,←he,h₂,h₂]
  refine ⟨⟨⟨e,e,inv,inv⟩,?_⟩,inv,he⟩
  intro a b
  apply unique
  intro z
  obtain ⟨w,rfl⟩ := L.surjective z
  change (e (a*b) : PSL2) • L w = ((e a * e b : Word) : PSL2) • L w
  rw [←he,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul,he,he]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
