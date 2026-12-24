import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianBridge

/-! The local smooth family and the global polar one coincide as marked classes. -/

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

theorem aligned
    (E : S → Ref ≃ₜ M) (q : S → Raw)
    (h : ∀ s : S, s.1 ∈ Strip → E s (Root) = p∞ ∧
      (∀ i : Fin 3, E s (referenceCentre P i.castSucc) = φ (![0, position s, 2] (σ i))) ∧
      (∀ i, ∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E s) x) ∧
      (∀ z, E s (referenceProjection R z) = φ (shift s (f₀ z))) ∧ Developed P (E s) (q s))
    {s : S} (hs : s.1 ∈ Strip)
    (u : S → Raw) (J : S → ℂ → ℂ) (hc : Continuous fun w : S × ℂ => J w.1 w.2)
    (h₀ : ∀ z, J s z = z)
    (hu : ∀ᶠ y in 𝓝 s, ∃ L : M ≃ₜ M,
      (∀ z, L (φ z) = φ (J y z)) ∧ L p∞ = p∞ ∧
      (∀ j : Fin 3, L (φ (![0, position s, 2] j)) = φ (![0, position y, 2] j)) ∧
      Developed P ((E s).trans L) (u y)) :
    ∀ᶠ y in 𝓝 s, toMarkedClass (q y) = toMarkedClass (u y) := by
  have hs' : ∀ᶠ y : S in 𝓝 s, y.1 ∈ Strip :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hs)
  obtain ⟨δ,hδ,hw⟩ := Metric.eventually_nhds_iff.mp (hs'.and hu)
  filter_upwards [ball_mem_nhds s hδ] with y hy
  obtain ⟨hy',L,hL,hI,hM,hd⟩ := hw hy
  let p := Path.segment s y
  have hp (t : unitInterval) : dist (p t) s < δ :=
    (convex_ball s δ).lineMap_mem (mem_ball_self hδ) hy t.property
  obtain ⟨hi,hm,_,he,_⟩ := h s hs
  obtain ⟨hi',hm',_,he',hq⟩ := h y hy'
  obtain ⟨U,hU,hU₀,hU₁,hU₂,hU₃⟩ :=
    point_path P e H B σ hs hy' (E s) (E y) hm hi' hm' he he' p (fun t => (hw (hp t)).1)
      (J ∘ p) (hc.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))
      (fun z => by rw [Function.comp_apply,p.source,h₀]) (fun t => by
        obtain ⟨K,hK,_,hT,_⟩ := (hw (hp t)).2
        exact ⟨K,hK,hT⟩)
  refine homotopic P (E y) ((E s).trans L) (q y) (u y) hq hd (fun j => ?_)
    U hU hU₀ (fun z => ?_) hU₂ hU₃
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Homeomorph.trans_apply,hi,hi',hI]
    · rw [Homeomorph.trans_apply,hm,hm',hM]
  · rw [hU₁,Function.comp_apply,p.target,Homeomorph.trans_apply,he,hL]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
