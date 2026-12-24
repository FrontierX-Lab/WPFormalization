import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutKernelPeriods
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration

/-! The literal directed physical edge frames determine all original
inner kernel markings, and every such marking has integer periods
in those same frames. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {r : ℕ} (a : Fin r → PSLAxis Γ) (hS : IsSimpleCut Γ a)
  (hNoncyc : ∀ v : Vertex Γ a, ¬IsCyclic (componentStabilizer Γ a v))

local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1

variable (l right : Fin r → Vertex Γ a)
  (hEdges : ∀ i, l i ≠ right i ∧
    (orderedLiftedWall Γ a i 1).val ⊆ frontier (componentRegion Γ a (l i)) ∧
    (orderedLiftedWall Γ a i 1).val ⊆ frontier (componentRegion Γ a (right i)))

include hS hNoncyc hEdges in
/-- Every chamberwise inner marking records exactly integer powers
of the actual primitive on the fixed physical edge frames. -/
theorem exists_original_physical_cut_kernel_periods
    (f : MulAut (Deck Γ)) (q : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f d = q v*d*(q v)⁻¹) :
    ∃ n : Fin r → ℤ, ∀ i, (q (l i))⁻¹*q (right i) = (a i).deck^(n i) := by
  classical
  have hOne (i : Fin r) : ∃ n : ℤ, (q (l i))⁻¹*q (right i) = (a i).deck^n := by
    obtain ⟨hNe,hL,hR⟩ := hEdges i
    let o := l i
    have hAdj : (dualGraph Γ a).Adj (l i) (right i) := ⟨hNe,W i,hL,hR⟩
    obtain ⟨j,d,m,hD,hM⟩ :=
      (original_cut_inner_marking_kernel_holonomy Γ a hS hNoncyc f q hf o).1 (l i) (right i) hAdj
    have hCanon : edgeStabilizer Γ a (l i) (right i) = Subgroup.zpowers (a i).deck := by
      rw [← wallStabilizer_eq_edgeStabilizer Γ a hS (W i) hNe hL hR]
      simpa only [one_mul,inv_one,mul_one] using wallStabilizer_eq_primitive_zpowers Γ a (W i) i 1 rfl
    change (q (l i))⁻¹*q (right i) = (d*(a j).deck*d⁻¹)^m at hM
    have hMem : (q (l i))⁻¹*q (right i) ∈ edgeStabilizer Γ a (l i) (right i) := by
      rw [hD,hM]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hCanon ▸ hMem)
    exact ⟨m,hm.symm⟩
  choose n hn using hOne
  exact ⟨n,hn⟩

include hS hNoncyc hEdges in
/-- Matching the physical directed weights on the chosen true primitive
walls determines the ambient marking up to a single inner automorphism. -/
theorem original_cut_kernel_conjugate_of_physical_weights
    (f g : MulAut (Deck Γ)) (q p : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f d = q v*d*(q v)⁻¹)
    (hg : ∀ v (d : Deck Γ), d • v = v → g d = p v*d*(p v)⁻¹)
    (hEq : ∀ i, (q (l i))⁻¹*q (right i) = (p (l i))⁻¹*p (right i)) (o : V) :
    ∃ b : Deck Γ, ∀ d, f d = b*g d*b⁻¹ := by
  let hCovF := (original_cut_inner_marking_kernel_holonomy Γ a hS hNoncyc f q hf o).2.1
  change ∀ d x y, (q (d • x))⁻¹*q (d • y) = d*((q x)⁻¹*q y)*d⁻¹ at hCovF
  let hCovG := (original_cut_inner_marking_kernel_holonomy Γ a hS hNoncyc g p hg o).2.1
  change ∀ d x y, (p (d • x))⁻¹*p (d • y) = d*((p x)⁻¹*p y)*d⁻¹ at hCovG
  refine original_cut_inner_markings_conjugate_of_matching_periods Γ a hS hNoncyc f g q p hf hg ?_ o
  intro x y hAdj
  obtain ⟨hne,Z,hx,hy⟩ := hAdj
  obtain ⟨i,d,hZ⟩ := Z.property
  obtain ⟨hNe,hL,hR⟩ := hEdges i
  have hW : moveWall Γ a d (W i) = Z := by
    rw [moveWall_orderedLiftedWall,mul_one]
    exact Subtype.ext hZ.symm
  have hL' := moveWall_frontier Γ a d (W i) hL
  have hR' := moveWall_frontier Γ a d (W i) hR
  rw [hW] at hL' hR'
  have hNe' : d • l i ≠ d • right i := (MulAction.injective d).ne hNe
  rcases same_wall_neighbor_pairs Γ a hS Z hne hNe' hx hy hL' hR' with h | h
  · rw [h.1,h.2,hCovF,hCovG,hEq]
  · have hInv : (q (right i))⁻¹*q (l i) = (p (right i))⁻¹*p (l i) := by
      simpa only [mul_inv_rev,inv_inv] using congrArg Inv.inv (hEq i)
    rw [h.1,h.2,hCovF,hCovG,hInv]

end WP.V5.Local.CutTree
