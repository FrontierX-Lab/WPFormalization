import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShorePolygon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreRead

/-! The signed native edge is inward at the corresponding physical side. -/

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

set_option maxHeartbeats 800000 in
-- The same translate aligns the edge generator and its entire chamber.
theorem signed_region (a : PSLAxis R.val) (S : CutSides a)
    (hc : Classes.trace l.group (κ 0) = OrbitSurface.projection l.group '' range a.axis)
    (u : l.group) (hWall : axisLift l.group (κ 0) u = axisWall a) (i : Fin 2) (t : Bool)
    (ht : let d := l.equivalence (u * (vS[(0, i)])⁻¹)
          d * (yS[(0, i)]) * d⁻¹ = if t then a.deck⁻¹ else a.deck) :
    let c := (D).edgeVertex (0, i)
    componentRegion a (if t then S.left else S.right) =
      l.equivalence (u * (vS[(0, i)])⁻¹) • cutComponent l.group F (z[c]) := by
  intro c
  let v := vS[(0, i)]
  let d := l.equivalence (u * v⁻¹)
  have hF : F = {κ 0} := by
    ext x
    simp [orderedCut]
  have hz := GlobalFactory.lift_mem l.group F (v[c])
  have hv : axisLift l.group (κ 0) v ⊆ frontier (pieceDomain l.group F (z[c])) :=
    OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β 0 i
  have hreg : ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
      componentRegion a C = d • cutComponent l.group F (z[c]) := by
    generalize hZ : z[c] = Z at hv hz
    rw [hF] at hv hz ⊢
    exact aligned_region R.val l a S (κ 0) hc u hWall (hs 0) Z hz v hv
  obtain ⟨B,hB,hC⟩ := hreg
  have hZ := mem_cutComponent l.group F (z[c]) hz
  have hI : Inward ((yS[(0, i)]) : PSL2) (z[c]) := by
    have h := OppositeRegluing.marked_side_actual_frame_sign l.group κ hi hs hd hf β 0 i _ hZ
    have hn := native_frame R.val l (κ 0) v
    have hh := inward_signed (Classes.length_pos l.group (κ 0)) hn (finTwoEquiv i) h
    fin_cases i <;> exact hh
  have hM := hI.move (d : PSL2)
  have hE : (d : PSL2) * ((yS[(0, i)]) : PSL2) * (d : PSL2)⁻¹ =
      if t then (a.deck : PSL2)⁻¹ else (a.deck : PSL2) := by
    change d * (yS[(0, i)]) * d⁻¹ = _ at ht
    fin_cases i <;> cases t <;> exact congrArg (fun b : Deck R.val => (b : PSL2)) ht
  rw [hE] at hM
  have hw : (d : PSL2) • (z[c]) ∈ componentRegion a B := by
    rw [hC]
    exact ⟨_,hZ,rfl⟩
  rw [← inward_side S hB hw t hM]
  exact hC

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
