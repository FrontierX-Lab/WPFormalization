import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShorePolygon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreRead

/-! Transport all boundary words to the selected physical component and form its polygon. -/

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



local notation "yS[" s "]" => (if finTwoEquiv (s).2 then (wS[s])⁻¹ else (wS[s]))

set_option maxHeartbeats 1200000 in
-- The boundary list is permitted to include both edges of one non-separating cut.
theorem physical_polygon (hP : ∀ i, PositiveParabolicPSL (P₀.generator i : PSL2))
    (c : Fin (D).components) (a : PSLAxis R.val) (C : CutComponent a)
    (d : Deck R.val) (hc : componentRegion a C = d • cutComponent l.group F (z[c]))
    (u v : List (Deck R.val))
    (hv : ((Finset.univ : Finset (E[c])).toList.map
      (fun j => d * (yS[j.val]) * d⁻¹)).Perm (u ++ v.map Inv.inv)) :
    ∃ A : Goldman.Polygon (componentStabilizer a C) u v,
      (∀ x ∈ A.ends, ForwardEnd P₀ x) ∧ A.ends.length = Fintype.card (C[c]) := by
  let K := componentStabilizer a C
  have h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c :=
    native_marked_vertex_stable l.group κ hi hs hd hf β c
  have hB := pants_peripheral_product (actualWPPants _ _ h₀) (actualWPPeripheral_positive _ _ h₀)
  obtain ⟨p,q,h,hp,hq⟩ := component_relation R l κ hi hs hd hf P₀ hP c h₀ hB
  obtain ⟨H,hH⟩ := translated_stabilizer R.val l F (z[c]) (hSub[c]) a C d hc
  let L := (Finset.univ : Finset (C[c])).toList.map (H ∘ p)
  let A := (Finset.univ : Finset (E[c])).toList.map (H ∘ q)
  have ha : (A.map Subtype.val).Perm (u ++ v.map Inv.inv) := by
    change ((List.map (H ∘ q) _).map Subtype.val).Perm _
    rw [List.map_map]
    have hh (j : E[c]) : (Subtype.val ∘ (H ∘ q)) j = d * (yS[j.val]) * d⁻¹ := by
      change (H (q j)).val = _
      rw [hH,hq]
    rw [funext hh]
    exact hv
  have he : Abelianization.of (L ++ A).prod = 1 := by
    have t := congrArg (Abelianization.lift (Abelianization.of.comp H.toMonoidHom)) h
    rw [map_mul,map_prod,map_prod,map_one] at t
    rw [List.prod_append,map_mul,map_list_prod,map_list_prod]
    simp only [L,A,List.map_map,Finset.prod_map_toList]
    exact t
  obtain ⟨B,hb⟩ := ordered_polygon K L A he u v ha
  refine ⟨B,?_,?_⟩
  · intro x hx
    rw [hb] at hx
    obtain ⟨_,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    refine ⟨j.val,(hp j).trans ?_⟩
    exact isConj_iff.mpr ⟨d,(hH (p j)).symm⟩
  rw [hb,List.length_map]
  simp [L]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
