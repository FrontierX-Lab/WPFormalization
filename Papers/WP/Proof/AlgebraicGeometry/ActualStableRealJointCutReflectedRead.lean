import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMirrorRecharts

/-! Retain the common reflection realizing every projection in the physical cuff atlas. -/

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
  {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P 0 M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P 0}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap


open Reflection Filling.Developing.Mirror
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


open Surgery

open scoped UpperHalfPlane

def ReflectsChart (J J' : Identification g C) : Prop :=
  ∃ (H : ℍ ≃ₜ ℍ) (e : MulAut Word), IsotopicToIdentity (H.trans vertical) ∧
    (∀ b : Word, ∀ y : ℍ, H ((b : PSL2) • y) = (e b : PSL2) • H y) ∧
    (∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) ∧
    ∃ κ : Raw → Raw, (∀ r b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))) ∧
      ∀ (Y : Physical.Object g n) (hy : Smooth Y.prestable.projection)
        (u : Raw), J.proj Y hy = toModuli u → J'.proj Y hy = toModuli (κ u)

theorem reflected_pair_recharts [Countable (MappingClass P M)]
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (j : Fin d₀) (R : Cut D j) (hp : ∀ b ∈ ends R, ForwardEnd P b)
    (hl : (ends R).length = n) (J : Identification g C)
    (α : Idx → V → Alt d₀ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen hr i, ∃ (u : V → Raw) (hu : Regular u x),
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (toMarkedClass (u z))) ∧
      ∀ v w, α i x ![v, w] =
        -surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v) :
    ∃ (J' : Identification g C) (σ : PositiveInternalCuffLengths g n → X₀) (hσ : WaistSection D σ),
      CuffSites (hr := hr) (sectionFN F hσ) C J' α ∧ Recharts (hr := hr) C J' α ∧
      ReflectsChart C J J' ∧
      ∀ (Y : Physical.Object g n) (hy : Smooth Y.prestable.projection) (a b : Fin n),
        pairMoment a b (J'.proj Y hy) = pairMoment a b (J.proj Y hy) := by
  obtain ⟨H,e,ho,hH,he,h⟩ := cuff_reversal D
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible P H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  let τ : Raw → Raw := fun r => ⟨_,reversal_admissible P H.symm e.symm (inverse_lift e H hH)
    (inverse_orientation H ho) (inverse_labels P e he) r⟩
  have hτ (r : Raw) (b) : (τ r).val.hom b = reflectingPSL (r.val.hom (e.symm b)) := rfl
  obtain ⟨J',hJ⟩ := mirror_identification P C e H hH he κ τ hκ hτ J
  choose A ha hc using fun k => marked_cut D k hP
  have hall (Y : Physical.Object g n) (hy : Smooth Y.prestable.projection) (a b : Fin n) :
      pairMoment a b (J'.proj Y hy) = pairMoment a b (J.proj Y hy) := by
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep (J.proj Y hy)
    rw [hJ Y hy ρ hρ.symm, ← hρ]
    exact pair_mirror e he ρ (κ ρ) (hκ ρ) a b
  have hpos : ∀ i, ∀ x ∈ smoothOpen hr i, ∃ (u : V → Raw) (hu : Regular u x),
      (∀ᶠ z in 𝓝 x, ∃ r, J'.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (toMarkedClass (u z))) ∧
      ∀ v w, α i x ![v, w] =
        surfaceFunctional hu (A j) (fun a ha' => (ha j a ha').peripheral) w v := by
    intro i x hx
    obtain ⟨u,hu,hh,hv⟩ := hread i x hx
    let y := κ ∘ u
    have ht (z : V) (a) : (y z).val.hom a = reflectingPSL ((u z).val.hom (e a)) := hκ _ a
    have hy := mirror_regular (u := u) (u' := y) e ht hu
    refine ⟨y,hy,?_,fun v w => (hv v w).trans ?_⟩
    · filter_upwards [hh] with z hz
      obtain ⟨r,hr⟩ := hz
      exact ⟨r,hJ _ r (u z) hr⟩
    by_cases hn : n = 0
    · exact (closed_mirror (u' := y) e ht h hu R _
        (List.length_eq_zero_iff.mp (hl.trans hn)) v w).symm.trans
        (closed_recut hn hy R hp hl (A j) (ha j) (hc j) v w)
    exact (pointed_mirror (u' := y) e ht (Nat.pos_of_ne_zero hn) he hu R _ v w).symm.trans
      (pointed_recut (Nat.pos_of_ne_zero hn) hy R hp hl (A j) (ha j) (hc j) v w)
  exact ⟨J', _, _, all_sites F C e κ hκ h he A ha hc j J' α hpos,
    all_recharts C hP (A j) (ha j) (hc j) J' α hpos, ⟨H,e,ho,hH,he,κ,hκ,hJ⟩,hall⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
