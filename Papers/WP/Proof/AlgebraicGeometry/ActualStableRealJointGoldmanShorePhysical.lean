import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreRegion

/-! Identify a native one-waist chamber with one of the two physical sides. -/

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


set_option maxHeartbeats 900000 in
-- Align the marked side and its unique positive generator by the same translate.
theorem physical_side (a : PSLAxis R.val) (S : CutSides a)
    (hc : Classes.trace l.group (κ 0) = OrbitSurface.projection l.group '' range a.axis)
    (u : l.group) (hWall : axisLift l.group (κ 0) u = axisWall a)
    (hu : l.equivalence (cutLiftGenerator l.group (κ 0) u) = a.deck ∨
      l.equivalence (cutLiftGenerator l.group (κ 0) u) = a.deck⁻¹)
    (i : Fin 2)
    (h₁ : Fintype.card {j // (D).edgeVertex j = (D).edgeVertex (0, i)} = 1)
    (hg : (D).genus ((D).edgeVertex (0, i)) = 0)
    (hk : 3 ≤ (D).boundaryCount ((D).edgeVertex (0, i))) :
    let c := (D).edgeVertex (0, i)
    ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
      (∃ d : Deck R.val, componentRegion a C = d • cutComponent l.group F (z[c])) ∧
      Nonempty (SingleChamber P₀ a C ((D).boundaryCount c)) := by
  intro c
  let v := OppositeRegluing.sideDeck l.group κ hi hs hd hf β 0 i
  let w := (WP.V5.Local.CutTree.nativeReferencePSLAxis R.val l (κ 0)).deck
  let d := l.equivalence (u * v⁻¹)
  have hF : F = {κ 0} := by
    ext x
    simp [orderedCut]
  have hz := GlobalFactory.lift_mem l.group F (v[c])
  have hv : axisLift l.group (κ 0) v ⊆ frontier (pieceDomain l.group F (z[c])) :=
    OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β 0 i
  generalize hZ : z[c] = Z at hv hz
  rw [hF] at hv hz
  obtain ⟨C,hSide,hC⟩ := aligned_region R.val l a S (κ 0) hc u hWall (hs 0) Z hz v hv
  rw [← hF,← hZ] at hC
  rw [← hZ]
  refine ⟨C,hSide,⟨d,hC⟩,?_⟩
  obtain ⟨A⟩ := native_one_waist R l κ hi hs hd hf P₀ (0, i) h₁ hg hk
  obtain ⟨H,hH⟩ := translated_stabilizer R.val l F (z[c]) (hSub[c]) a C d hC
  apply A.toSingle a C d H hH
  have he : d * (l.equivalence v * w * (l.equivalence v)⁻¹) * d⁻¹ =
      l.equivalence (cutLiftGenerator l.group (κ 0) u) := by
    have hG : l.equivalence (cutLiftGenerator l.group (κ 0) u) =
        l.equivalence u * w * (l.equivalence u)⁻¹ := by
      rw [cutLiftGenerator,map_mul,map_mul,map_inv]
      rfl
    rw [hG]
    dsimp only [d]
    rw [map_mul,map_inv]
    group
  exact hu.imp (he.trans ·) (he.trans ·)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
