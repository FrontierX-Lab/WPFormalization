import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairSites
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRankDrop

/-! All regular lifts have the same physical pairing in every pants decomposition. -/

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


def Recharts (J : Identification g C) (α : Idx → V → Alt d₀ 2) : Prop :=
  ∀ i, ∀ x ∈ smoothOpen hr i,
    (∃ m : V → X₀, Represented m x ∧
      ∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (m z)) ∧
    ∀ m : V → X₀, Represented m x →
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (m z)) →
      0 < n → ∀ D : ReferencePants G P g, ClassicalFNCoordinates D 0 →
      ∃ B : ClassicalFNCoordinates D 0, ContDiffAt ℝ 1 (coords B ∘ m) x ∧
        ∀ v w, α i x ![v, w] = cuffPairing B m x v w

theorem all_recharts [Countable (MappingClass P M)]
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    {j : Fin d₀} (R : Cut D j) (hp : ∀ b ∈ ends R, ForwardEnd P b)
    (hl : (ends R).length = n) (J : Identification g C)
    (α : Idx → V → Alt d₀ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen hr i, ∃ (u : V → Raw) (hu : Regular u x),
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (toMarkedClass (u z))) ∧
      ∀ v w, α i x ![v, w] =
        surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v) :
    Recharts (hr := hr) C J α := by
  intro i x hx
  obtain ⟨u, hu, hf, hv⟩ := hread i x hx
  refine ⟨⟨toMarkedClass ∘ u, represented_raw hu, hf⟩, ?_⟩
  intro m hm ht hn E B
  obtain ⟨H,e,ho,hH,he,h⟩ := cuff_reversal E
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible P H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  choose A ha hc using fun k => marked_cut E k hP
  let B' := centredFN (intrinsicFN B) e κ hκ
  refine ⟨B', centred_represented B e κ hκ h hm, fun v w => ?_⟩
  obtain ⟨r, hy, hz⟩ := hm
  have heq : ∀ᶠ z in 𝓝 x, forgetMarking P 0 (toMarkedClass (u z)) =
      forgetMarking P 0 (toMarkedClass (r z)) := by
    filter_upwards [hf, ht, hz] with z h₁ h₂ h₃
    rw [h₃]
    obtain ⟨_, h₁⟩ := h₁
    obtain ⟨_, h₂⟩ := h₂
    exact h₁.symm.trans h₂
  rw [hv, pointed_recut hn hu R hp hl (A j) (ha j) (hc j),
    ← all_surface B e κ hκ h he A ha hc (j := j) hu v w,
    all_unique B C e κ hκ h he A ha hc j hu hy heq v w]
  exact cuff_germ B' (m := toMarkedClass ∘ r) hz v w

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
