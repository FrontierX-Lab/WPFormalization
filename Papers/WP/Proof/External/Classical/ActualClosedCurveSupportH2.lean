import Papers.WP.Proof.External.Classical.ActualCofiniteSupportH2
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Mathlib.Topology.KrullDimension

/-!
# Actual curve modules have vanishing H² on the ambient scheme

An irreducible curve need not be smooth or reduced here. Every closed
point outside a nonempty open has coheight one, and there are only
finitely many such points in the noetherian setting.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.NefFoundations.NativeCuts

variable {Y X : Scheme.{0}} [IrreducibleSpace ↥Y] [NoetherianSpace ↥Y]

attribute [local instance] specializationOrder

/-- All subsets of the complement of a nonempty open on a noetherian
irreducible curve are closed, even if the curve has nilpotents. -/
theorem omitted_subset_closed (hd : topologicalKrullDim Y ≤ 1) (U : Y.Opens)
    (hu : (U : Set Y).Nonempty) (D : Set Y) (hs : D ⊆ (U : Set Y)ᶜ) : IsClosed D := by
  have hb (y : Y) : coheight y ≤ 1 := by
    have h := coheight_le_krullDim y
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y))] at h
    exact WithBot.coe_le_coe.mp (h.trans hd)
  have h₁ (y : Y) (hy : y ∈ D) : coheight y = 1 := by
    have hg : y ≠ genericPoint ↥Y := by
      intro e
      obtain ⟨z, hz⟩ := hu
      exact hs hy (e.symm ▸ (genericPoint_specializes z).mem_open U.isOpen hz)
    have hl : y < genericPoint ↥Y := lt_of_le_of_ne (genericPoint_specializes y) hg
    have hp := coheight_strictAnti hl ((hb _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
    exact le_antisymm (hb y) (Order.one_le_iff_pos.mpr (zero_le.trans_lt hp))
  have hclosed (y : Y) (hy : y ∈ D) : IsClosed ({y} : Set Y) := by
    apply closure_eq_iff_isClosed.mp
    refine Set.Subset.antisymm ?_ subset_closure
    intro z hz
    have hle : z ≤ y := specializes_iff_mem_closure.mpr hz
    by_contra hn
    have hlt := coheight_strictAnti (lt_of_le_of_ne hle hn)
      ((hb _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
    rw [h₁ y hy] at hlt
    exact not_lt_of_ge (hb z) hlt
  let Z := (U : Set Y)ᶜ
  have hc : IsClosed Z := U.isOpen.isClosed_compl
  let _ : QuasiSober Z := (Topology.IsClosedEmbedding.subtypeVal hc).quasiSober
  have hp : closure Z ≠ Set.univ := by
    rw [hc.closure_eq]
    obtain ⟨z, hz⟩ := hu
    intro e
    exact (show z ∈ Z from e.symm ▸ Set.mem_univ z) hz
  have hf : D.Finite := (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hp).subset
    (fun z hz => ⟨hs hz, h₁ z hz⟩)
  simpa only [Set.biUnion_of_singleton] using hf.isClosed_biUnion hclosed

/-- The actual image of a closed curve satisfies the topological
criterion in the ambient space. -/
theorem closed_curve_complements (i : Y ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim Y ≤ 1) :
    ClosedComplementSubsets (X := X.toTopCat) (Set.range i) := by
  intro U x hx hi D hs
  obtain ⟨y, rfl⟩ := hi
  have he : i '' (i ⁻¹' D) = D :=
    Set.image_preimage_eq_of_subset (fun _ hz => (hs hz).1)
  rw [← he]
  exact i.isClosedMap _ (omitted_subset_closed hd (i ⁻¹ᵁ U) ⟨y, hx⟩ _
    (fun _ hz => (hs hz).2))

/-- Any module on a closed irreducible curve has zero H² after its actual
direct image. There is no quasi-coherence assumption on the module. -/
theorem closed_curve_nativeH2_zero {K : Type} [Field K] [NoetherianSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) (i : Y ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim Y ≤ 1) (M : Y.Modules) :
    Subsingleton (actualNativeAffineModuleCohomology q
      ((Scheme.Modules.pushforward i).obj M) 2) := by
  let _ := structureHasExt X
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj ((Scheme.Modules.pushforward i).obj M)
  apply curve_support_nativeH2_zero F i.isClosedEmbedding.isClosed_range
    (closed_curve_complements i hd)
  intro W hw
  let N := (SheafOfModules.toSheaf Y.ringCatSheaf).obj M
  change Subsingleton (N.obj.obj (op (i ⁻¹ᵁ W)))
  refine ⟨fun _ _ => ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext N.property
  intro y hy
  exact (hw (i y) hy ⟨y, rfl⟩).elim

end WP.NefFoundations.NativeCuts
