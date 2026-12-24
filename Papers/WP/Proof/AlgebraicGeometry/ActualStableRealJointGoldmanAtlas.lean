import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanHamiltonian

/-! Transfer the Hamilton identity to all markings of the actual stable chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


open BorderedWP

variable (Q : Pair P L)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {x : RealModel (WP.dimension g n)} {i : Index (families hr)}
    {N : Scalar hr L} {j : Fin (WP.dimension g n)}


def moved (C : InversePrecompositionAction P L M) (a : M.geometricAut) (u : V → Raw)
    (x : V) : Raw := ⟨precompose P L a (u x),C.admissible a (u x)⟩

theorem regular_moved (C : InversePrecompositionAction P L M) (a : M.geometricAut)
    (h : Regular u x) : Regular (moved C a u) x :=
  fun b => h (a.val.symm b)

theorem open_moved (C : InversePrecompositionAction P L M) (a : M.geometricAut)
    (h : 𝓝 (toMarkedClass (u x)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 x)) :
    𝓝 (toMarkedClass (moved C a u x)) ≤
      Filter.map (BorderedWP.toMarkedClass ∘ moved C a u) (𝓝 x) := by
  let _ := C.action
  let b := mappingClassOf P M a
  let f : X₀ ≃ₜ X₀ :=
    { toFun := C.action.smul b
      invFun := C.action.smul b⁻¹
      left_inv := inv_smul_smul b
      right_inv := smul_inv_smul b
      continuous_toFun := C.continuous _
      continuous_invFun := C.continuous _ }
  have hf : BorderedWP.toMarkedClass ∘ moved C a u = f ∘ BorderedWP.toMarkedClass ∘ u :=
    funext fun z => (C.on_representatives a (u z)).symm
  have hh := show Filter.map f _ ≤ Filter.map f _ from Filter.map_mono h
  rw [Homeomorph.map_nhds_eq,Filter.map_map,← hf] at hh
  rwa [show toMarkedClass (moved C a u x) = f (toMarkedClass (u x)) from congrFun hf x]

def LocalLaw (D : ReferencePants G P g) (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      ∃ hu : Regular u z, ∀ a : M.geometricAut, ∀ j, Agreement hr D N i (regular_moved C a hu) j

include F in
theorem LocalLaw.chart {J : Identification g C} (ha : LocalLaw hr D J N)
    (hp : ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x) : ChartLaw hr D J N := by
  intro i y hy
  obtain ⟨v,hv⟩ := ha i y hy
  refine ⟨BorderedWP.toMarkedClass ∘ v,?_,fun b => ?_⟩
  · filter_upwards [hv] with z hz
    obtain ⟨h,he,_,h',_⟩ := hz
    exact ⟨⟨v,h',Eventually.of_forall fun _ => rfl⟩,h,he⟩
  let _ := M.inner_normal
  obtain ⟨a,hb⟩ := QuotientGroup.mk_surjective (b : M.geometricAut ⧸ M.inner)
  change mappingClassOf P M a = b at hb
  subst b
  filter_upwards [hv,(smooth_open hr i).mem_nhds hy] with z hz hs
  obtain ⟨_,_,ho,h',hc⟩ := hz
  exact hamiltonian_congr hr (hamiltonian hr F (hc a) (hp i z hs) (open_moved C a ho))
    (Eventually.of_forall fun t => (C.on_representatives _ _).symm)


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
