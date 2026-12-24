import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreProjected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreContour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreLetter

/-! Sew both oriented half-edges into the separating polygon or the returning polygon. -/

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

set_option maxHeartbeats 1300000 in
-- In the returning case both signed generators are read in the same left frame.
theorem read_both (hP : ∀ i, PositiveParabolicPSL (P₀.generator i : PSL2))
    (i j : Fin 1 × Fin 2) (hij : i ≠ j) (d e : Deck R.val)
    (hl : componentRegion (a₀) (S₀).left = d • (ch[i]))
    (hr : componentRegion (a₀) (S₀).right = e • (ch[j]))
    (hlw : d * (yS[i]) * d⁻¹ = (a₀).deck⁻¹)
    (hrw : e * (yS[j]) * e⁻¹ = (a₀).deck) :
    ∃ A : Cut B k, (∀ v ∈ ends A, ForwardEnd P₀ v) ∧ (ends A).length = n := by
  have hConn := cut_connected l.group κ hi hs hd hf β
  by_cases h : edge[i] = edge[j]
  · have hh : ch[j] = ch[i] :=
      congrArg (fun c => cutComponent l.group F (z[c])) h.symm
    rw [hh] at hr
    obtain ⟨N,hN⟩ := returning_letter (S₀) d e hl hr
    let p := returnEdge (a₀).deck N.stableLetter
    have he : d * (yS[j]) * d⁻¹ = p := by
      unfold p returnEdge
      rw [hN,← hrw]
      group
    have hlist : ((Finset.univ : Finset (E[edge[i]])).toList.map
        (fun u => d * (yS[u.val]) * d⁻¹)).Perm ([p] ++ [(a₀).deck].map Inv.inv) := by
      refine ((returning_edges (D) i j hij h).map _).trans ?_
      change [d * (yS[j]) * d⁻¹,d * (yS[i]) * d⁻¹].Perm [p,(a₀).deck⁻¹]
      rw [he,hlw]
    obtain ⟨L,hL,h₁⟩ := physical_polygon R l κ hi hs hd hf P₀ hP (edge[i])
      (a₀) (S₀).left d hl [p] [(a₀).deck] hlist
    exact ⟨.inr ⟨N,L⟩,hL,h₁.trans (returning_count (D) i j hij hConn h)⟩
  have hsep : IsSeparatingCut (S₀) := separating_regions (S₀) d e hl hr
    (not_translated R.val l F (v[edge[i]]) (v[edge[j]])
      ((componentEquiv l.group κ hi hs hd hf β).symm.injective.ne h))
  have hlist₁ : ((Finset.univ : Finset (E[edge[i]])).toList.map
      (fun u => d * (yS[u.val]) * d⁻¹)).Perm ([] ++ [(a₀).deck].map Inv.inv) := by
    rw [single_edge (D) i j h]
    change [d * (yS[i]) * d⁻¹].Perm [(a₀).deck⁻¹]
    rw [hlw]
  have hlist₂ : ((Finset.univ : Finset (E[edge[j]])).toList.map
      (fun u => e * (yS[u.val]) * e⁻¹)).Perm ([(a₀).deck] ++ [].map Inv.inv) := by
    rw [single_edge (D) j i (Ne.symm h)]
    change [e * (yS[j]) * e⁻¹].Perm [(a₀).deck]
    rw [hrw]
  obtain ⟨L,hL,h₁⟩ := physical_polygon R l κ hi hs hd hf P₀ hP (edge[i])
    (a₀) (S₀).left d hl [] [(a₀).deck] hlist₁
  obtain ⟨M,hM,h₂⟩ := physical_polygon R l κ hi hs hd hf P₀ hP (edge[j])
    (a₀) (S₀).right e hr [(a₀).deck] [] hlist₂
  refine ⟨.inl ⟨hsep,L,M⟩,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (hL v) (hM v)
  change (L.ends ++ M.ends).length = _
  rw [List.length_append,h₁,h₂,separate_count (D) i j hConn h]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
