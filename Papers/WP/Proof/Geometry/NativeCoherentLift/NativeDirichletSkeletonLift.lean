import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletFundamentalPresentation
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletLinearGauges
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletPhysicalSigns
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSkeletonCW
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativePrimalGraphTransfer

/-! The literal primal arcs lift between their actual vertex gauges.
Opposite arcs are the actual reversed paths up to endpoint reparametrization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "S" => nativeSurfaceGroup Γ hTF
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N
local notation "V" => NativeDirichletSkeletonVertex hTF F hModel hCenter

/-- The same projected original polygon vertex used by the finite skeleton graph. -/
def nativePrimalVertex (i : Fin N) : V := ⟨WP.V5.Local.Representation.projection S (v i), i, rfl⟩

local notation "W" => nativePrimalVertex hTF F hModel hCenter
local notation "X" => nativeDirichletSkeleton Γ hTF
local notation "VS" => nativeDirichletSkeletonVertexPoint hTF F hModel hCompact hCenter
local notation "BS" => nativeDirichletSkeletonArc hTF F hModel hCompact hCenter

include hCompact in
/-- The same original cyclic side as a path into the exact projected
frontier. This uses the true geometric chord parameter. -/
def nativePrimalArcPath (i : Fin N) : Path (VS (W i)) (VS (W (ρ i))) where
  toFun := BS i
  continuous_toFun := (continuous_nativeDirichletProjectedArc hTF F hModel hCenter i).subtype_mk _
  source' := nativeDirichletSkeletonArc_zero hTF F hModel hCompact hCenter i
  target' := nativeDirichletSkeletonArc_one hTF F hModel hCompact hCenter i

/-- The genuine upper-plane lift of an original primal side, based at its
chosen original reference vertex. Its endpoint is the inverse actual
native transport specified by the two real gauges. -/
theorem exists_nativePrimalArc_gauge_lift
    (rep : V → ℍ) (G : Fin N → nativeProjectedLinearGroup Γ)
    (hG : ∀ i, G i • rep (W i) = v i) (i : Fin N) :
    ∃ l : Path (rep (W i)) ((primalSideGaugeTransport ρ G i)⁻¹ • rep (W (ρ i))),
      ∀ t, WP.V5.Local.Representation.projection S (l t) = (nativePrimalArcPath hTF F hModel hCompact hCenter i t).val := by
  let B := nativeDirichletArc F hModel hCenter
  let d := primalSideGaugeTransport ρ G i
  let k (t : I) := (G i)⁻¹ • B i t
  refine ⟨{
    toFun := k
    continuous_toFun := (continuous_const_smul ((G i)⁻¹)).comp (continuous_nativeDirichletArc F hModel hCenter i)
    source' := ?_
    target' := ?_ }, ?_⟩
  · change (G i)⁻¹ • B i 0 = rep (W i)
    dsimp only [B]
    rw [nativeDirichletArc_zero, ← hG, inv_smul_smul]
  · change (G i)⁻¹ • B i 1 = d⁻¹ • rep (W (ρ i))
    dsimp only [B]
    rw [nativeDirichletArc_one, ← hG]
    dsimp only [d, primalSideGaugeTransport]
    rw [mul_inv_rev, inv_inv, mul_smul]
  · intro t
    let project := nativeProjectedLinearGroup_project Γ
    have hAct : (G i)⁻¹ • B i t = (project ((G i)⁻¹)) • B i t := by
      change ((G i)⁻¹).val • B i t = _
      rw [← mk_smul]
      rfl
    change WP.V5.Local.Representation.projection S ((G i)⁻¹ • B i t) = WP.V5.Local.Representation.projection S (B i t)
    rw [hAct]
    exact projection_smul S _ _

include hCompact in
/-- True endpoints identifying the reverse of one projected side with its
opposite projected side. -/
theorem nativePrimalVertex_opposite_endpoints (i : Fin N) :
    W i = W (ρ (τ i)) ∧ W (ρ i) = W (τ i) := by
  obtain ⟨h₀, h₁⟩ := nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i
  constructor
  · apply Subtype.ext
    change WP.V5.Local.Representation.projection S (v i) = WP.V5.Local.Representation.projection S (v (ρ (τ i)))
    rw [← h₀, projection_smul]
  · apply Subtype.ext
    change WP.V5.Local.Representation.projection S (v (ρ i)) = WP.V5.Local.Representation.projection S (v (τ i))
    rw [← h₁, projection_smul]

/-- An opposite projected side is the same true path class, reversed
using its exact fractional chord reparametrization. -/
theorem nativePrimalArcPath_opposite_homotopic
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (i : Fin N) :
    let h := nativePrimalVertex_opposite_endpoints hTF F hModel hCompact hCenter i
    let path := nativePrimalArcPath hTF F hModel hCompact hCenter
    (path i).Homotopic ((path (τ i)).symm.cast (congrArg VS h.1) (congrArg VS h.2)) := by
  let h := nativePrimalVertex_opposite_endpoints hTF F hModel hCompact hCenter i
  let path := nativePrimalArcPath hTF F hModel hCompact hCenter
  let reverse := (path (τ i)).symm.cast (congrArg VS h.1) (congrArg VS h.2)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (L i)
  let A := kleinActionDenom g (klein (v i))
  let B := kleinActionDenom g (klein (v (ρ i)))
  have hA : 0 < A := kleinActionDenom_pos g _ (klein_norm_lt_one _)
  have hB : 0 < B := kleinActionDenom_pos g _ (klein_norm_lt_one _)
  let u (t : I) : I := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B hA hB t⟩
  let w (t : I) := unitInterval.symm (u t)
  have ht : Continuous (fun t : I => (t : ℝ)) := continuous_subtype_val
  have hnum : Continuous (fun t : I => (1 - (t : ℝ)) * A) := (continuous_const.sub ht).mul_const _
  have hu : Continuous u := (hnum.div (hnum.add (ht.mul_const B))
    (fun t => (weightedChordDenom_pos A B hA hB t).ne')).subtype_mk _
  have hw : Continuous w := unitInterval.continuous_symm.comp hu
  have hw₀ : w 0 = 0 := by
    apply Subtype.ext
    change 1 - reverseChordWeight A B 0 = 0
    simp [reverseChordWeight, hA.ne']
  have hw₁ : w 1 = 1 := by
    apply Subtype.ext
    change 1 - reverseChordWeight A B 1 = 1
    simp [reverseChordWeight]
  have hL₀ : L i • v i = v (ρ (τ i)) := by
    rw [← mk_smul, hL]
    exact (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).1
  have hL₁ : L i • v (ρ i) = v (τ i) := by
    rw [← mk_smul, hL]
    exact (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).2
  have he : path i = reverse.reparam w hw hw₀ hw₁ := by
    ext t
    change WP.V5.Local.Representation.projection S (nativeDirichletArc F hModel hCenter i t) =
      WP.V5.Local.Representation.projection S (nativeDirichletArc F hModel hCenter (τ i) (unitInterval.symm (w t)))
    have hMove : L i • nativeDirichletArc F hModel hCenter i t = nativeDirichletArc F hModel hCenter (τ i) (u t) :=
      native_reversedKleinChord_projective_weight (L i) (v i) (v (ρ i)) (v (τ i)) (v (ρ (τ i))) hL₀ hL₁ t
    rw [show unitInterval.symm (w t) = u t from unitInterval.symm_symm _, ← hMove, ← mk_smul, hL]
    exact (projection_smul S ((a i)⁻¹ : Γ) _).symm
  change (path i).Homotopic reverse
  rw [he]
  exact ⟨(Path.Homotopy.reparam reverse w hw hw₀ hw₁).symm⟩

#print axioms exists_nativePrimalArc_gauge_lift
#print axioms nativePrimalArcPath_opposite_homotopic

end WP.V5.Stage1.CoherentLift

/-! The existing compact PSL Dirichlet skeleton receives the true linear
edge assignment. Its ambient projection remains the original native
covering monodromy at the chosen original lifted basepoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology RelCWComplex
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.FiniteGraphPI1 WP.Topology.FiniteNativeGraph

/-- Based closure commutes with reversal of an actual relative path,
including the actual identifications of its two chosen vertices. -/
private theorem rootedArcClass_eq_inverse_of_opposite {V X : Type*} [TopologicalSpace X]
    (point : V → X) {x : X} (P : ∀ u, Path x (point u)) {a b c d : V}
    (p : Path (point a) (point b)) (q : Path (point c) (point d))
    (ha : a = d) (hb : b = c) (h : p.Homotopic (q.symm.cast (congrArg point ha) (congrArg point hb))) :
    (Path.Homotopic.Quotient.mk ((P a).trans (p.trans (P b).symm)) : FundamentalGroup X x) =
      @Inv.inv (FundamentalGroup X x) inferInstance
        (Path.Homotopic.Quotient.mk ((P c).trans (q.trans (P d).symm))) := by
  cases ha
  cases hb
  have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q.symm :=
    Path.Homotopic.Quotient.eq.mpr h
  change Path.Homotopic.Quotient.mk ((P a).trans (p.trans (P b).symm)) =
    (Path.Homotopic.Quotient.mk ((P b).trans (q.trans (P a).symm))).symm
  simp only [Path.Homotopic.Quotient.mk_trans, he, Path.Homotopic.Quotient.mk_symm]
  change (Path.Homotopic.Quotient.mk (P a)).trans
    ((Path.Homotopic.Quotient.mk q).symm.trans (Path.Homotopic.Quotient.mk (P b)).symm) =
      ((Path.Homotopic.Quotient.mk (P b)).trans
        ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (P a)).symm)).symm
  rw [WP.Topology.PathClassAlgebra.symm_trans_eq, WP.Topology.PathClassAlgebra.symm_trans_eq]
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.trans_assoc]

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "S" => nativeSurfaceGroup Γ hTF
local notation "X" => nativeDirichletSkeleton Γ hTF
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N
local notation "V" => NativeDirichletSkeletonVertex hTF F hModel hCenter
local notation "J" => NativeDirichletSkeletonEdge hTF F hModel hCompact hCenter
local notation "W" => nativePrimalVertex hTF F hModel hCenter
local notation "VS" => nativeDirichletSkeletonVertexPoint hTF F hModel hCompact hCenter
local notation "BS" => nativeDirichletSkeletonArc hTF F hModel hCompact hCenter
local notation "arc" => nativePrimalArcPath hTF F hModel hCompact hCenter
local notation "CW" => nativeDirichletSkeletonCW hTF F hModel hCompact hCenter

/-- The actual native skeleton CW has no cells above dimension one. -/
theorem nativeDirichletSkeletonCW_no_higher_local :
    let _ : CWComplex (univ : Set X) := CW
    ∀ n, 2 ≤ n → IsEmpty (cell (univ : Set X) n) := by
  letI : CWComplex (univ : Set X) := CW
  change ∀ n, 2 ≤ n → IsEmpty (cell (univ : Set X) n)
  intro n hn
  change IsEmpty (graphCell V J n)
  obtain ⟨m,h⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [h]
  change IsEmpty PEmpty
  infer_instance

variable [CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))]

/-- Chosen linear vertex gauges give one homomorphism on the actual
skeleton. Every literal oriented arc has its assigned endpoint transport,
including the original unchosen opposite arc. -/
theorem exists_nativeDirichlet_primal_skeleton_linear_lift
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (rep : V → ℍ) (hRep : ∀ x, WP.V5.Local.Representation.projection S (rep x) = x.val)
    (G : Fin N → nativeProjectedLinearGroup Γ) (hG : ∀ i, G i • rep (W i) = v i)
    (hOpp : ∀ i, primalSideGaugeTransport ρ G (τ i) = (primalSideGaugeTransport ρ G i)⁻¹)
    (root : V) :
    let _ : CWComplex (univ : Set X) := CW
    let _ : T2Space (OrbitSurface S) := native_t2Space S
    let _ : PathConnectedSpace X := nativeDirichletSkeleton_pathConnected Γ hTF
    let hhigh := nativeDirichletSkeletonCW_no_higher_local hTF F hModel hCompact hCenter
    let R := cwRootRoute hhigh root
    let d := primalSideGaugeTransport ρ G
    let A : J → nativeProjectedLinearGroup Γ := fun e => d e.val
    let K := cwRootTransfer hhigh root A
    let inclusion : C(X, OrbitSurface S) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ T : FundamentalGroup X (VS root) →* nativeProjectedLinearGroup Γ,
      ((nativeProjectedLinearGroup_project Γ).comp T =
        (nativeSurface_fundamentalGroup Γ hTF (rep root)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq inclusion (hRep root).symm)) ∧
      ∀ i, T (Path.Homotopic.Quotient.mk ((R (W i)).trans ((arc i).trans (R (W (ρ i))).symm))) =
        (K (W (ρ i)))⁻¹ * d i * K (W i) := by
  letI : CWComplex (univ : Set X) := CW
  letI : T2Space (OrbitSurface S) := native_t2Space S
  letI : PathConnectedSpace X := nativeDirichletSkeleton_pathConnected Γ hTF
  letI : RelCWComplex.Finite (univ : Set X) := nativeDirichletSkeletonCW_finite hTF F hModel hCompact hCenter
  let hhigh := nativeDirichletSkeletonCW_no_higher_local hTF F hModel hCompact hCenter
  let R := cwRootRoute hhigh root
  let d := primalSideGaugeTransport ρ G
  let A : J → nativeProjectedLinearGroup Γ := fun e => d e.val
  let K := cwRootTransfer hhigh root A
  let inc : C(X, OrbitSurface S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hPoint (u : V) : WP.Topology.FiniteGraphPI1.vertexPoint («X» := X) u = VS u := nativeDirichletSkeletonCW_vertex hTF F hModel hCompact hCenter u
  have hArc (j : J) (t : I) : WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j t = BS j.val t := by
    change (CW).map 1 j (edgeParameter t) = BS j.val t
    have he : edgeParameter t = ![2 * (t : ℝ) - 1] := by
      funext k
      fin_cases k
      rfl
    rw [he]
    exact nativeDirichletSkeletonCW_edge hTF F hModel hCompact hCenter j t
  have hLeft (j : J) : WP.Topology.FiniteGraphPI1.leftVertex («X» := X) j = W j.val := by
    apply WP.Topology.FiniteGraphPI1.vertexPoint_injective («X» := X)
    calc
      _ = WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j 0 := (Path.source _).symm
      _ = _ := by
        rw [hArc, nativeDirichletSkeletonArc_zero, hPoint]
        rfl
  have hRight (j : J) : WP.Topology.FiniteGraphPI1.rightVertex («X» := X) j = W (ρ j.val) := by
    apply WP.Topology.FiniteGraphPI1.vertexPoint_injective («X» := X)
    calc
      _ = WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j 1 := (Path.target _).symm
      _ = _ := by
        rw [hArc, nativeDirichletSkeletonArc_one, hPoint]
        rfl
  have hR (u : V) : WP.V5.Local.Representation.projection S (rep u) = inc (WP.Topology.FiniteGraphPI1.vertexPoint («X» := X) u) := by
    rw [hPoint]
    exact hRep u
  have hEdge (j : J) : ∃ l : Path (rep (WP.Topology.FiniteGraphPI1.leftVertex («X» := X) j)) ((A j)⁻¹ • rep (WP.Topology.FiniteGraphPI1.rightVertex («X» := X) j)),
      ∀ t, WP.V5.Local.Representation.projection S (l t) = inc (WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j t) := by
    obtain ⟨l, hl⟩ := exists_nativePrimalArc_gauge_lift hTF F hModel hCompact hCenter rep G hG j.val
    refine ⟨l.cast (congrArg rep (hLeft j))
      (congrArg (fun u : V => (A j)⁻¹ • rep u) (hRight j)), fun t => ?_⟩
    change WP.V5.Local.Representation.projection S (l t) = inc
      (WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j t)
    rw [hArc j t]
    exact hl t
  obtain ⟨T, hT, hMatch⟩ := exists_nativePrimalGraph_linear_transfer Γ hTF inc hhigh root rep hR A hEdge
  -- The root point is the same definition as the zero-cell characteristic map.
  change ∃ T : FundamentalGroup X (WP.Topology.FiniteGraphPI1.vertexPoint («X» := X) root) →* nativeProjectedLinearGroup Γ, _ ∧ _
  refine ⟨T, hMatch, ?_⟩
  have hEach (j : J) : T (Path.Homotopic.Quotient.mk ((R (W j.val)).trans ((arc j.val).trans
      (R (W (ρ j.val))).symm))) = (K (W (ρ j.val)))⁻¹ * d j.val * K (W j.val) := by
    have hTj := hT j
    rw [cwRoutedGenerator_eq_path] at hTj
    have hPaths : ((R (WP.Topology.FiniteGraphPI1.leftVertex («X» := X) j)).trans ((WP.Topology.FiniteGraphPI1.orientedEdgePath («X» := X) j).trans (R (WP.Topology.FiniteGraphPI1.rightVertex («X» := X) j)).symm)) =
      ((R (W j.val)).trans ((arc j.val).trans (R (W (ρ j.val))).symm)) := by
      ext t
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · rw [hLeft]
      · exact congrArg (fun z : X => z.val) (hArc j _)
      · rw [hRight]
    rw [hPaths, hRight, hLeft] at hTj
    exact hTj
  intro i
  by_cases hi : i < τ i
  · exact hEach ⟨i, hi⟩
  · have ht := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter
    have hj : τ i < i := lt_of_le_of_ne (le_of_not_gt hi)
      (nativeDirichletCyclicPairing_ne hTF F hModel hCompact hCenter i)
    let j : J := ⟨τ i, by rwa [ht]⟩
    have he := nativePrimalVertex_opposite_endpoints hTF F hModel hCompact hCenter i
    have hRel := rootedArcClass_eq_inverse_of_opposite VS R (arc i) (arc (τ i)) he.1 he.2
      (nativePrimalArcPath_opposite_homotopic hTF F hModel hCompact hCenter L hL i)
    have hChosenValue : T (Path.Homotopic.Quotient.mk ((R (W (τ i))).trans
        ((arc (τ i)).trans (R (W (ρ (τ i)))).symm))) =
          (K (W (ρ (τ i))))⁻¹ * d (τ i) * K (W (τ i)) := hEach j
    calc
      _ = T ((Path.Homotopic.Quotient.mk ((R (W (τ i))).trans
          ((arc (τ i)).trans (R (W (ρ (τ i)))).symm)) :
            FundamentalGroup X (WP.Topology.FiniteGraphPI1.vertexPoint («X» := X) root))⁻¹) :=
        congrArg T hRel
      _ = (T (Path.Homotopic.Quotient.mk ((R (W (τ i))).trans
          ((arc (τ i)).trans (R (W (ρ (τ i)))).symm))))⁻¹ :=
        map_inv T _
      _ = ((K (W (ρ (τ i))))⁻¹ * d (τ i) * K (W (τ i)))⁻¹ :=
        congrArg (fun g : nativeProjectedLinearGroup Γ => g⁻¹) hChosenValue
      _ = _ := by
        have hK₀ : K (W (ρ (τ i))) = K (W i) := congrArg K he.1.symm
        have hK₁ : K (W (τ i)) = K (W (ρ i)) := congrArg K he.2.symm
        have hdOpp : d (τ i) = (d i)⁻¹ := hOpp i
        change ((K (W (ρ (τ i))))⁻¹ * d (τ i) * K (W (τ i)))⁻¹ =
          (K (W (ρ i)))⁻¹ * d i * K (W i)
        rw [hK₀, hK₁, hdOpp]
        group

#print axioms exists_nativeDirichlet_primal_skeleton_linear_lift

end WP.V5.Stage1.CoherentLift

/-! A linear lift on the actual compact Dirichlet skeleton descends
through the original attachment once it kills the entire original frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Topology HomotopicalAlgebra
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

private theorem fundamentalGroup_map_comp_apply
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x u = FundamentalGroup.map g (f x) (FundamentalGroup.map f x u) := by
  induction u using Path.Homotopic.Quotient.ind with
  | mk p =>
    change Path.Homotopic.Quotient.mk (p.map (g.comp f).continuous) =
      Path.Homotopic.Quotient.mk ((p.map (f).continuous).map g.continuous)
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl

private theorem fundamentalGroup_map_transport_back
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X y) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map (f).continuous)).symm
      (FundamentalGroup.map f y u) = FundamentalGroup.map f x
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm u) := by
  induction u using Path.Homotopic.Quotient.ind with
  | mk u =>
    change Path.Homotopic.Quotient.mk ((p.map (f).continuous).trans
      ((u.map (f).continuous).trans (p.map (f).continuous).symm)) =
      Path.Homotopic.Quotient.mk ((p.trans (u.trans p.symm)).map (f).continuous)
    rw [Path.map_trans,Path.map_trans,Path.map_symm]

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable [hCompactSurface : CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))]

local notation "S" => nativeSurfaceGroup Γ hTF
local notation "X" => nativeDirichletSkeleton Γ hTF
local notation "U" => nativeDirichletFrontier Γ
local notation "f" => TopCat.Hom.hom (nativeDirichletFrontierProjection Γ hTF)
local notation "inc" => TopCat.Hom.hom (nativeDirichletSkeletonInclusion Γ hTF)
local notation "cell" => nativeDirichletAttachCells Γ hTF

include hTF hCompactSurface in
/-- The actual upstairs frontier is path connected by its established
homeomorphism with the original disk boundary. -/
theorem nativeDirichletFrontier_pathConnected : PathConnectedSpace U := by
  let e := Hatcher.diskBoundaryTwoHomeomorphCircle.symm.trans (nativeDirichletDiskBoundary Γ hTF)
  exact e.surjective.pathConnectedSpace e.continuous

private theorem nativeDirichletAttachingFamily_factor (i : (cell).ι) :
    Hatcher.VanKampen.CellAttachmentCover.attachingFamily cell i =
      f ∘ nativeDirichletDiskBoundary Γ hTF := by
  rfl

/-- Killing the whole actual unpaired frontier suffices for the real
Hatcher attachment, with the chosen lift of the original basepoint. -/
theorem exists_nativeDirichlet_linear_lift_of_frontier
    (u₀ : U) (z : ℍ) (hz : projection S z = (f u₀).val)
    (T : FundamentalGroup X (f u₀) →* nativeProjectedLinearGroup Γ)
    (hProj : (nativeProjectedLinearGroup_project Γ).comp T =
      (nativeSurface_fundamentalGroup Γ hTF z).toMonoidHom.comp
        (FundamentalGroup.mapOfEq (x := f u₀) inc (show inc (f u₀) = projection S z from hz.symm)))
    (hTrivial : T.comp (FundamentalGroup.map f u₀) = 1) :
    ∃ lifting : Γ →* SL(2, ℝ), ∀ a : Γ, (QuotientGroup.mk (lifting a) : PSL2) = a.val := by
  letI := nativeDirichletFrontier_pathConnected hTF
  letI := nativeDirichletSkeleton_pathConnected Γ hTF
  let b := nativeDirichletDiskBoundary Γ hTF
  let x := f u₀
  let u₁ := b Hatcher.diskBoundaryTwoBasepoint
  let p : Path u₀ u₁ := PathConnectedSpace.somePath _ _
  let paths (i : (cell).ι) : Path x
      (Hatcher.VanKampen.CellAttachmentCover.attachingFamily cell i Hatcher.diskBoundaryTwoBasepoint) :=
    (p.map (f).continuous).cast rfl (congrFun (nativeDirichletAttachingFamily_factor hTF i) _)
  let A := Hatcher.VanKampen.twoCellAttachingNormalSubgroup cell x paths
  letI : A.Normal := Hatcher.VanKampen.twoCellAttachingNormalSubgroup_normal cell x paths
  let bmap : C(Hatcher.VanKampen.CellAttachmentCover.Boundary.{0} 2,U) := ⟨b,b.continuous⟩
  let v := (FundamentalGroup.map bmap Hatcher.diskBoundaryTwoBasepoint
    Hatcher.VanKampen.AuxiliaryCellAttachment.diskBoundaryTwoGenerator)
  have hPaths (i : (cell).ι) : paths i = p.map (f).continuous := by
    apply Path.ext
    rfl
  have hRelations (i : (cell).ι) :
      Hatcher.VanKampen.twoCellAttachingLoop cell x paths i =
        FundamentalGroup.map f u₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm v) := by
    unfold Hatcher.VanKampen.twoCellAttachingLoop
    rw [hPaths i, ← fundamentalGroup_map_transport_back]
    congr 1
  have hKer : A ≤ T.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change T (Hatcher.VanKampen.twoCellAttachingLoop cell x paths i) = 1
    rw [hRelations i]
    exact congrArg (fun h : FundamentalGroup U u₀ →* nativeProjectedLinearGroup Γ =>
      h ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm v)) hTrivial
  let Tbar := QuotientGroup.lift A T hKer
  let e₀ := Hatcher.fundamentalGroup_quotient_of_attachTwoCells cell x paths
  let e₁ : FundamentalGroupoid.mk x.val ≅ FundamentalGroupoid.mk (projection S z) :=
    eqToIso (congrArg FundamentalGroupoid.mk hz.symm)
  let e := (e₀.trans e₁.conj).trans (nativeSurface_fundamentalGroup Γ hTF z)
  have hEq : (nativeProjectedLinearGroup_project Γ).comp Tbar = e.toMonoidHom := by
    apply MonoidHom.ext
    intro r
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A r
    have he := Hatcher.fundamentalGroup_quotient_of_attachTwoCells_mk cell x paths g
    change nativeProjectedLinearGroup_project Γ (Tbar (QuotientGroup.mk' A g)) =
      nativeSurface_fundamentalGroup Γ hTF z (e₁.conj (e₀ (QuotientGroup.mk' A g)))
    calc
      _ = nativeProjectedLinearGroup_project Γ (T g) := rfl
      _ = nativeSurface_fundamentalGroup Γ hTF z (e₁.conj ((FundamentalGroup.map inc x) g)) :=
        congrArg (fun h : FundamentalGroup X x →* Γ => h g) hProj
      _ = _ := congrArg (fun w : FundamentalGroup (OrbitSurface S) x.val =>
        nativeSurface_fundamentalGroup Γ hTF z (e₁.conj w)) he.symm
  refine ⟨(nativeProjectedLinearGroup Γ).subtype.comp (Tbar.comp e.symm.toMonoidHom),fun a => ?_⟩
  have ha := congrArg (fun h : FundamentalGroup X x ⧸ A →* Γ => h (e.symm a)) hEq
  change nativeProjectedLinearGroup_project Γ (Tbar (e.symm a)) = e (e.symm a) at ha
  rw [e.apply_symm_apply] at ha
  exact congrArg Subtype.val ha

end WP.V5.Stage1.CoherentLift
