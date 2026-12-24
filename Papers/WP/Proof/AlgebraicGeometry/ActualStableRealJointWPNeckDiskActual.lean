import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskEndpoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskAnalytic

/-! A two-point coordinate disk containing the minimizing locus has positive FN monodromy. -/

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods Physical Physical.Origin Reflection
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {g : ℕ} {P : PeripheralSystem R.val n} (D : ReferencePants R P g)
    (j : Fin (WP.dimension g n)) (u : BorderedWP.MarkedRepresentation P 0)
local notation "a₀" => D.axis j
local notation "s₀" => D.sides j
local notation "Γ" => BorderedWP.markedImage u
local notation "f₀" => markedReferenceDeckEquiv u
local notation "R₁" =>
  (Subtype.mk Γ (FN.Admissible.cofinite (Subtype.property (completeMarking u)))
    : CofiniteSurfaceGroup)
local notation "P₁" => WPSource.markedImagePeripheral (completeMarking u)
local notation "p₁" => referenceProjection (R₁)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

local notation "D₀" => ball (0 : ℂ) 1
variable [ChartedSpace ℂ M]
    (K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage u))
    (hι : InjOn φ (ball (0 : ℂ) 1))
    (hω : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
    {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hy' : y ≠ 0)
    (i₀ i₁ : Fin n) (h₀ : K (φ 0) = markedCentre u i₀) (h₁ : K (φ y) = markedCentre u i₁)
    (hpair : ∀ z ∈ ball (0 : ℂ) 1, ∀ i, K (φ z) = markedCentre u i → z = 0 ∨ z = y)
local notation "q₀" => u.val.hom (PSLAxis.deck (a₀))
local notation "X₀" => K.symm ∘ (p₁)

include hι hω hy hy' h₀ h₁ hpair
set_option maxHeartbeats 880000 in
-- Compare the analytic marking with both deck actions and the physical minimizing locus.
theorem physical_twist
    (hmin : ∀ z : ℍ, dist z ((q₀) • z) = physicalLength (q₀) → X₀ z ∈ φ '' D₀) :
    ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M ≃ₜ M)
      (l : ℍ ≃ₜ ℍ),
      w (circleParam 0) = y ∧ (∀ z, w z ∈ D₀) ∧ turn w hc hn = 1 ∧
      Continuous (fun u : ℝ × M => J u.1 u.2) ∧ (∀ x, J 0 x = x) ∧
      (∀ t, J t (φ y) = φ (w (circleParam t))) ∧
      (∀ i, K.symm (markedCentre u i) ≠ φ y → ∀ t,
        J t (K.symm (markedCentre u i)) = K.symm (markedCentre u i)) ∧
      (∀ i, ⇑(J 1) =ᶠ[𝓝 (K.symm (markedCentre u i))] id) ∧
      (∀ z, X₀ (l z) = J 1 (X₀ z)) ∧
      ∃ A : MulAut Word, GeometricMarkingChange P A ∧
        ∃ v : Raw, toModuli u = toModuli v ∧ (∀ d, v.val.hom d = u.val.hom (A d)) ∧
          (∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) ∧
          ∀ (B : BorderedWP.ClassicalFNCoordinates D 0) (e : MulAut Word) (κ : Raw → Raw)
            (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))),
            CuffReversal D e →
              let X := classReflection e κ hκ (toMarkedClass u)
              let Y := classReflection e κ hκ (toMarkedClass v)
              waist D Y = waist D X ∧ ∀ i,
                raw B Y i / cuff D i Y = raw B X i / cuff D i X + if i = j then 1 else 0 := by
  obtain ⟨b,B,hb,hp,hl,hr,hn⟩ := physical_axis D j u
  let T := K.symm.toHomeomorph
  have ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (T ∘ (p₁)) :=
    (K.symm.contMDiff.of_le (by simp)).comp (reference_analytic (R₁))
  have hq : (q₀) = (b.deck : PSL2) := by rw [hb]; rfl
  have ht (t : I) : T (p₁ (b.axis (t.val * b.period))) ∈ φ '' D₀ := by
    apply hmin
    rw [← hp,hq,b.translates,b.isometry.dist_eq,Real.dist_eq]
    simp [abs_of_pos b.period_pos]
  have hK (z : ℂ) : φ z ∈ range (T ∘ (p₁)) ↔ ∀ i, K (φ z) ≠ markedCentre u i := by
    rw [← reference_range (G := R₁) (P₁) T (φ z)]
    apply forall_congr'
    intro i
    constructor
    · intro h e
      apply h
      exact (K.symm_apply_apply _).symm.trans (congrArg K.symm e)
    intro h e
    apply h
    exact (congrArg K e).trans (K.apply_symm_apply _)
  have h₀' : φ 0 ∉ range (T ∘ (p₁)) := fun h => (hK 0).mp h i₀ h₀
  have h₁' : φ y ∉ range (T ∘ (p₁)) := fun h => (hK y).mp h i₁ h₁
  have hpair' (z) (hz : z ∈ D₀) (h : φ z ∉ range (T ∘ (p₁))) : z = 0 ∨ z = y := by
    rw [hK] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact hpair z hz i hi
  obtain ⟨w,hc,hw,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hL,hleft,hright⟩ :=
    analytic_meridian (R := R₁) (P₁) T B φ hι hω ha ht hn hy hy' h₀' h₁' hpair'
  refine ⟨w,hc,hw,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hL,
    physical_endpoint D j u T (J 1) l i₀ hfinal hL ?_ ?_⟩
  · exact fun d hd => hleft _ ((hl d).mpr hd)
  intro d hd z
  have hh := hright _ ((hr d).mpr hd) z
  rw [hb,← map_inv,← map_mul,← map_mul] at hh
  exact hh

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
