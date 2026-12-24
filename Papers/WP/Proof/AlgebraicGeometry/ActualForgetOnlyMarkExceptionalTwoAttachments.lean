import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreExternalAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPointFibreCount

/-! The two unmarked branches on the original exceptional component attach
to two distinct original nodes, with one retained branch at each node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem asPair {α : Type*} {S : Set α} (hS : S.ncard = 2) {x : α} (hx : x ∈ S) :
    ∃ y : α, x ≠ y ∧ S = {x, y} := by
  obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.mp hS
  rw [h] at hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ⟨b, hab, h⟩
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨a, hab.symm, h.trans (Set.pair_comm _ _)⟩

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev Q := F.prestable.geometricFibres K y

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev ν :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev B [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] :=
  actualNodalNormalizedConductor (q F y)
private abbrev nf [IsReduced (C F y)] [IsNoetherian (C F y)] :=
  (actualGenericStalkCoproductMap (C F y)).fromNormalization
private abbrev orig [IsProper (q F y)] := actualNodalSingularι (q F y)
private abbrev branchToNode [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] :
    B F y ⟶ actualNodalSingularScheme (q F y) :=
  pullback.snd (nf F y) (orig F y)
private abbrev branchOnComponent [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] :
    Set (B F y) :=
  (pullback.fst (nf F y) (orig F y)) ⁻¹' Set.range (actualNormalizationComponentι (q F y) e j)

set_option maxRecDepth 4100 in
set_option maxHeartbeats 3800000 in
-- Use the actual two-point conductor fibres at the two attachment nodes.
/-- The two conductor branches of the actual exceptional component lie over
distinct original nodes, each with a single branch on the retained curve. -/
theorem actualForgetOnlyMarkExceptional_distinctTwoAttachments
    (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (Q F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : IsProper (q F y) := (Q F y).proper
    ∃ c₀ c₁ d₀ d₁ : B F y, c₀ ≠ c₁ ∧
      branchOnComponent F y e j = {c₀, c₁} ∧
      d₀ ∉ branchOnComponent F y e j ∧ d₁ ∉ branchOnComponent F y e j ∧
      branchToNode F y c₀ ≠ branchToNode F y c₁ ∧
      ((branchToNode F y) ⁻¹' {branchToNode F y c₀}) = {c₀, d₀} ∧
      ((branchToNode F y) ⁻¹' {branchToNode F y c₁}) = {c₁, d₁} := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (Q F y).proper
  let _ : Finite ↥(B F y) := actualNodalNormalizedConductor_finite (q F y) e
    (Q F y).nodal (Q F y).dimension.le
  let S := branchOnComponent F y e j
  let b := branchToNode F y
  have hS : S.ncard = 2 :=
    (actualNodalNormalizedConductor_component_ncard (q F y) e (Q F y).nodal
      (Q F y).dimension.le j).trans hBranches
  have hFibre (t : actualNodalSingularScheme (q F y)) : (b ⁻¹' {t}).ncard = 2 :=
    actualNodalNormalizedConductor_fibre_ncard (q F y) e (Q F y).nodal (Q F y).dimension.le t
  obtain ⟨k, hjk, x, hxj, hxk, hx⟩ :=
    actualForgetOnlyMarkBadFibre_exists_externalNode F y e j hRange hGenus hBranches
  obtain ⟨c₀, hc₀, d₀, hd₀, hAttach⟩ :=
    actualNodalNormalizedConductor_externalBranch_of_component_intersection
      (q F y) e hjk hxj hxk hx
  have hc₀' : c₀ ∈ S := hc₀
  have hd₀' : d₀ ∉ S := hd₀
  have hAttach' : b c₀ = b d₀ := hAttach
  obtain ⟨c₁, hc, hPair⟩ := asPair hS hc₀'
  have hc₁ : c₁ ∈ S := by rw [hPair]; exact Set.mem_insert_of_mem _ rfl
  have hc₀d₀ : c₀ ≠ d₀ := fun h => hd₀' (h ▸ hc₀')
  have hF₀ : b ⁻¹' {b c₀} = {c₀, d₀} := by
    apply (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
    · exact Set.insert_subset_iff.mpr ⟨rfl, Set.singleton_subset_iff.mpr hAttach'.symm⟩
    · rw [hFibre, Set.ncard_pair hc₀d₀]
  have hNode : b c₀ ≠ b c₁ := by
    intro h
    have hc₁' : c₁ ∈ b ⁻¹' {b c₀} := h.symm
    rw [hF₀] at hc₁'
    rcases Set.mem_insert_iff.mp hc₁' with he | he
    · exact hc he.symm
    · exact hd₀' ((Set.mem_singleton_iff.mp he) ▸ hc₁)
  obtain ⟨d₁, hc₁d₁, hF₁⟩ :=
    asPair (hFibre (b c₁)) (show c₁ ∈ b ⁻¹' {b c₁} from rfl)
  have hd₁ : d₁ ∉ S := by
    intro hd
    rw [hPair] at hd
    rcases Set.mem_insert_iff.mp hd with he | he
    · have h : d₁ ∈ b ⁻¹' {b c₁} := by
        rw [hF₁]
        exact Set.mem_insert_of_mem _ rfl
      exact hNode (he ▸ h)
    · exact hc₁d₁ (Set.mem_singleton_iff.mp he).symm
  exact ⟨c₀, c₁, d₀, d₁, hc, hPair, hd₀', hd₁, hNode, hF₀, hF₁⟩

end WP.AlgebraicGeometry.MarkedCurves
