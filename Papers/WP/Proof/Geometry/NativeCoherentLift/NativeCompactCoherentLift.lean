import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletPhysicalSigns
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSkeletonCW
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSkeletonLift
import Papers.WP.Proof.Topology.FiniteGraph.RootedTransfers

/-! The compact case of the real coherent lift on the original native
projective quotient. The actual upstairs frontier kills the attachment
for the exact linear lift of the original projected skeleton. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
open Set Topology RelCWComplex
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.FiniteGraphPI1 WP.Topology.FiniteNativeGraph WP.Topology.LocalPathGeneration

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable [compactOrbit : CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))]
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "S" => nativeSurfaceGroup Γ hTF
local notation "X" => nativeDirichletSkeleton Γ hTF
local notation "Y" => nativeDirichletFrontier Γ
local notation "W" => nativePrimalVertex hTF F hModel hCenter
local notation "V" => NativeDirichletSkeletonVertex hTF F hModel hCenter
local notation "J" => NativeDirichletSkeletonEdge hTF F hModel hCompact hCenter
local notation "VS" => nativeDirichletSkeletonVertexPoint hTF F hModel hCompact hCenter
local notation "BS" => nativeDirichletSkeletonArc hTF F hModel hCompact hCenter
local notation "VF" => nativeDirichletFrontierVertex F hModel hCompact hCenter
local notation "AF" => nativeDirichletFrontierArc F hModel hCompact hCenter
local notation "CWX" => nativeDirichletSkeletonCW hTF F hModel hCompact hCenter
local notation "CWY" => nativeDirichletFrontierCW F hModel hCompact hCenter
local notation "arc" => nativePrimalArcPath hTF F hModel hCompact hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N
local notation "f" => TopCat.Hom.hom (nativeDirichletFrontierProjection Γ hTF)

private theorem nativeDirichletFrontierCW_no_higher :
    let _ : CWComplex (univ : Set Y) := CWY
    ∀ n, 2 ≤ n → IsEmpty (cell (univ : Set Y) n) := by
  letI : CWComplex (univ : Set Y) := CWY
  change ∀ n, 2 ≤ n → IsEmpty (cell (univ : Set Y) n)
  intro n hn
  change IsEmpty (graphCell (Fin N) (Fin N) n)
  obtain ⟨m,hm⟩ : ∃ m, n = m + 2 := ⟨n - 2,by omega⟩
  rw [hm]
  change IsEmpty PEmpty
  infer_instance

include hTF compactOrbit F hModel hCompact hCenter in
/-- A wholly native compact Dirichlet polygon gives the required section. -/
theorem exists_real_lifting_hom_of_native_compact_polygon :
    ∃ «σ» : Γ →* SL(2, ℝ), ∀ b : Γ, (QuotientGroup.mk («σ» b) : PSL2) = b.val := by
  classical
  obtain ⟨L,hL,hInv⟩ := exists_nativeDirichlet_paired_linear_representatives hTF F hModel hCompact hCenter
  obtain ⟨U,s,ε,hU,hs,hε,hPair,hProd,hCorner⟩ :=
    exists_nativeDirichlet_physical_corner_signs hTF F hModel hCompact hCenter L hL hInv
  obtain ⟨A,hA,hInvA,hWords⟩ := exists_nativeDirichlet_corrected_linear_side_representatives
    hTF F hModel hCompact hCenter L hL hInv U s ε hU hs hε hCorner hPair hProd
  obtain ⟨rep,hG0,hRep,hGMem,hGPoint,hGauge⟩ :=
    exists_nativeDirichlet_primal_vertex_gauges hTF F hModel hCompact hCenter A hA hWords
  let L' (i : Fin N) : nativeProjectedLinearGroup Γ := ⟨A i,by
    change (QuotientGroup.mk (A i) : PSL2) ∈ Γ
    rw [hA i]
    exact ((a i)⁻¹ : Γ).property⟩
  let G (i : Fin N) : nativeProjectedLinearGroup Γ := ⟨hG0 i,hGMem i⟩
  have hInv' (i : Fin N) : L' (τ i) = (L' i)⁻¹ := Subtype.ext (hInvA i)
  have hNext (i : Fin N) : G (ρ (τ i)) = L' i * G i := Subtype.ext (hGauge i)
  have hOpp (i : Fin N) := primalSideGaugeTransport_opposite ρ τ
    (nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter) L' G hInv' hNext i
  let i₀ : Fin N := ⟨0,by have h := three_le_affineVertices (nativeComparisonFamily F) hCompact _ hCenter; omega⟩
  let root : V := W i₀
  letI : T2Space (OrbitSurface S) := native_t2Space S
  letI : CWComplex (univ : Set X) := CWX
  letI : CWComplex (univ : Set Y) := CWY
  letI : RelCWComplex.Finite (univ : Set X) := nativeDirichletSkeletonCW_finite hTF F hModel hCompact hCenter
  letI : RelCWComplex.Finite (univ : Set Y) := nativeDirichletFrontierCW_finite F hModel hCompact hCenter
  letI : PathConnectedSpace X := nativeDirichletSkeleton_pathConnected Γ hTF
  letI : PathConnectedSpace Y := nativeDirichletFrontier_pathConnected hTF
  let hX := nativeDirichletSkeletonCW_no_higher_local hTF F hModel hCompact hCenter
  let hY := nativeDirichletFrontierCW_no_higher F hModel hCompact hCenter
  let R := cwRootRoute hX root
  let P := cwRootPathExtension hX root
  let d := primalSideGaugeTransport ρ G
  let K := cwRootTransfer hX root (fun j : J => d j.val)
  let D (i : Fin N) := G i * K (W i)
  have hG (i : Fin N) : G i • rep (W i) = nativeDirichletVertex F hModel hCenter i := hGPoint i
  obtain ⟨T,hTProj,hTEdge⟩ := exists_nativeDirichlet_primal_skeleton_linear_lift
    hTF F hModel hCompact hCenter A hA rep hRep G hG hOpp root
  have hPoint (i : Fin N) : f (vertexPoint («X» := Y) i) = vertexPoint («X» := X) (W i) := rfl
  have hArc (i : Fin N) (t : I) : orientedEdgePath («X» := Y) i t = AF i t := by
    change (CWY).map 1 i (edgeParameter t) = AF i t
    have he : edgeParameter t = ![2 * (t : ℝ) - 1] := by
      funext k
      fin_cases k
      rfl
    rw [he]
    exact nativeDirichletFrontierCW_edge F hModel hCompact hCenter i t
  have hLft (i : Fin N) : leftVertex («X» := Y) i = i := by
    apply vertexPoint_injective
    calc
      _ = orientedEdgePath («X» := Y) i 0 := (Path.source _).symm
      _ = _ := by rw [hArc,nativeDirichletFrontierArc_zero] <;> rfl
  have hRgt (i : Fin N) : rightVertex («X» := Y) i = ρ i := by
    apply vertexPoint_injective
    calc
      _ = orientedEdgePath («X» := Y) i 1 := (Path.target _).symm
      _ = _ := by rw [hArc,nativeDirichletFrontierArc_one] <;> rfl
  have hTrivial : T.comp (FundamentalGroup.map f (vertexPoint («X» := Y) i₀)) = 1 := by
    apply cwGraph_map_trivial_of_projected_edge_gauges hY i₀ f P
      (cwRootPathExtension_root hX root) T D
    intro i
    let p := (orientedEdgePath («X» := Y) i).map (f).continuous
    have hStart : VS (W i) = f (vertexPoint («X» := Y) (leftVertex i)) := by
      rw [hLft i,hPoint] <;> rfl
    have hEnd : VS (W (ρ i)) = f (vertexPoint («X» := Y) (rightVertex i)) := by
      rw [hRgt i,hPoint] <;> rfl
    have hMap : p.cast hStart hEnd = arc i := by
      apply Path.ext
      funext t
      change f (orientedEdgePath («X» := Y) i t) = (arc i) t
      rw [hArc] <;> rfl
    have hMapClass : (Path.Homotopic.Quotient.mk p).cast hStart hEnd =
        Path.Homotopic.Quotient.mk (arc i) := by
      rw [← Path.Homotopic.Quotient.mk_cast,hMap]
    rw [← closeClass_cast P (Path.Homotopic.Quotient.mk p) hStart hEnd,hMapClass]
    change T ((Path.Homotopic.Quotient.mk (P (vertexPoint («X» := X) (W i)))).trans
      ((Path.Homotopic.Quotient.mk (arc i)).trans
        (Path.Homotopic.Quotient.mk (P (vertexPoint («X» := X) (W (ρ i))))).symm)) = _
    have hPathAtVertex (u : V) : P (vertexPoint («X» := X) u) = R u :=
      cwRootPathExtension_vertex («X» := X) hX root u
    rw [hPathAtVertex (W i), hPathAtVertex (W (ρ i)),
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    change T (Path.Homotopic.Quotient.mk ((R (W i)).trans ((arc i).trans (R (W (ρ i))).symm))) =
      (D (rightVertex («X» := Y) i))⁻¹ * D (leftVertex («X» := Y) i)
    have hEdge : T (Path.Homotopic.Quotient.mk ((R (W i)).trans ((arc i).trans (R (W (ρ i))).symm))) =
        (K (W (ρ i)))⁻¹ * d i * K (W i) := hTEdge i
    rw [hEdge, hLft i, hRgt i]
    dsimp only [D,d,primalSideGaugeTransport]
    group
  exact exists_nativeDirichlet_linear_lift_of_frontier hTF (vertexPoint («X» := Y) i₀)
    (rep root) (hRep root) T hTProj hTrivial

include hTF compactOrbit in
/-- The actual compact native surface admits the original real linear lift. -/
theorem exists_real_lifting_hom_of_compact_native_quotient :
    ∃ «σ» : Γ →* SL(2, ℝ), ∀ b : Γ, (QuotientGroup.mk («σ» b) : PSL2) = b.val := by
  obtain ⟨F,comparison,hf,hModel,hCompact,hCenter⟩ := compact_native_dirichlet_actual_polygon Γ hTF
  have hEq : comparison = nativeComparisonFamily F := funext hf
  cases hEq
  exact exists_real_lifting_hom_of_native_compact_polygon hTF F hModel hCompact hCenter

#print axioms exists_real_lifting_hom_of_native_compact_polygon
#print axioms exists_real_lifting_hom_of_compact_native_quotient

end WP.V5.Stage1.CoherentLift
