import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreSigned
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreReturn

/-! Order the two native incidences by the physical cuff direction. -/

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


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Stage1.FermiCollar
open scoped Pointwise
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n : ℕ}
  (κ : Fin 1 → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
set_option quotPrecheck false
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl


local notation "vS[" s "]" => OppositeRegluing.sideDeck l.group κ hi hs hd hf β (s).1 (s).2
local notation "wS[" s "]" => l.equivalence (cutLiftGenerator l.group (κ (s).1) (vS[s]))


local notation "C[" c "]" => {j : Fin n // (D).cuspVertex j = c}
local notation "E[" c "]" => {j : Fin 1 × Fin 2 // (D).edgeVertex j = c}



local notation "yS[" s "]" => (if finTwoEquiv (s).2 then (wS[s])⁻¹ else (wS[s]))

variable {g : ℕ} (B : ReferencePants R P₀ g) (k : Fin (WP.dimension g n))
local notation "a₀" => B.axis k
local notation "S₀" => B.sides k
local notation "edge[" i "]" => (D).edgeVertex i
local notation "ch[" i "]" => cutComponent l.group F (z[edge[i]])

include hi hs hd hf

set_option maxHeartbeats 950000 in
-- Reversing the native representative interchanges the indices but leaves the cut unchanged.
theorem align_both (hP : ∀ i, PositiveParabolicPSL (P₀.generator i : PSL2))
    (hc : Classes.trace l.group (κ 0) = OrbitSurface.projection l.group '' range (a₀).axis)
    (u : l.group) (hWall : axisLift l.group (κ 0) u = axisWall (a₀))
    (hu : l.equivalence (cutLiftGenerator l.group (κ 0) u) = (a₀).deck ∨
      l.equivalence (cutLiftGenerator l.group (κ 0) u) = (a₀).deck⁻¹) :
    ∃ A : Cut B k, (∀ v ∈ ends A, ForwardEnd P₀ v) ∧ (ends A).length = n := by
  let d (i : Fin 2) := l.equivalence (u * (vS[(0, i)])⁻¹)
  let p := l.equivalence (cutLiftGenerator l.group (κ 0) u)
  have he (i : Fin 2) : d i * (wS[(0, i)]) * (d i)⁻¹ = p := by
    unfold d p cutLiftGenerator
    simp only [map_mul,map_inv]
    group
  have h₀ : d 0 * (yS[(0, 0)]) * (d 0)⁻¹ = p := he 0
  have h₁ : d 1 * (yS[(0, 1)]) * (d 1)⁻¹ = p⁻¹ := by
    change d 1 * (wS[(0, 1)])⁻¹ * (d 1)⁻¹ = p⁻¹
    rw [← he 1]
    group
  have hreg := signed_region R l κ hi hs hd hf P₀ (a₀) (S₀) hc u hWall
  rcases hu with h | h
  · have hl := h₁.trans (congrArg Inv.inv h)
    have hr := h₀.trans h
    exact read_both R l κ hi hs hd hf P₀ B k hP (0, 1) (0, 0) (by decide) (d 1) (d 0)
      (hreg 1 true hl) (hreg 0 false hr) hl hr
  have hl := h₀.trans h
  have hr := (h₁.trans (congrArg Inv.inv h)).trans (inv_inv _)
  exact read_both R l κ hi hs hd hf P₀ B k hP (0, 0) (0, 1) (by decide) (d 0) (d 1)
    (hreg 0 true hl) (hreg 1 false hr) hl hr

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
