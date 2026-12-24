import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreRelation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreCancel

/-! Pants relations yield positive products including one and two punctures. -/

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
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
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
local notation "E[" c "]" => {j : Fin r × Fin 2 // (D).edgeVertex j = c}


set_option maxHeartbeats 950000 in
-- Each cuff is read in two conjugate frames, so only its exponent survives abelianization.
theorem pants_product (hP : ∀ i, PositiveParabolicPSL (P₀.generator i : PSL2))
    (hk : ∀ c, 3 ≤ (D).boundaryCount c) :
    (∏ i, Abelianization.of (P₀.generator i)) = 1 := by
  let d (i : Fin r) := (WP.V5.Local.CutTree.nativeReferencePSLAxis R.val l (κ i)).deck
  apply cancel_halfwalls (D) (fun i => Abelianization.of (P₀.generator i))
    (fun i => Abelianization.of (d i))
  intro c
  have h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c :=
    native_marked_vertex_stable l.group κ hi hs hd hf β c
  have hB := peripheral_product (actualWPPeripheral _ _ h₀) (hk c)
    (actualWPPeripheral_positive _ _ h₀)
  obtain ⟨p,q,h,hp,hq⟩ := component_relation R l κ hi hs hd hf P₀ hP c h₀ hB
  let m := Subgroup.inclusion (hSub[c])
  have he : (∏ i, Abelianization.of (m (p i))) * (∏ j, Abelianization.of (m (q j))) = 1 := by
    have t := congrArg (Abelianization.lift (Abelianization.of.comp m)) h
    rw [map_mul,map_prod,map_prod,map_one] at t
    exact t
  refine Eq.trans ?_ he
  congr 1
  · exact Finset.prod_congr rfl fun i _ => map_conjugate_ends Abelianization.of (hp i)
  apply Finset.prod_congr rfl
  intro j _
  have hh : IsConj (d j.val.1) (wS[j.val]) := by
    refine isConj_iff.mpr ⟨l.equivalence (vS[j.val]),?_⟩
    rw [cutLiftGenerator,map_mul,map_mul,map_inv]
    rfl
  have a := map_conjugate_ends Abelianization.of hh
  change _ = Abelianization.of (Subgroup.inclusion (hSub[c]) (q j))
  rw [hq]
  split
  · rw [map_inv,a]
  exact a

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
