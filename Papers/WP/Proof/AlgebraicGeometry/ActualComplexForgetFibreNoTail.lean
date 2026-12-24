import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentTwoPointStabilizer

/-! A rational tail carrying only the forgotten mark contradicts finite automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
local notation "L" => projectiveLine ℂ
local notation "π" => lineStructureMorphism ℂ

theorem nontrivial_line {X : Scheme.{0}} (j : L ⟶ X) [IsClosedImmersion j] :
    ¬ (Set.range j).Subsingleton := by
  let l := complexTrinionGeometricFibreMarkedIso (𝟙 k) ℂ (𝟙 k)
  let f := l.iso.hom ≫ j
  let o := IsLocalRing.closedPoint ℂ
  let a := Tail.model.prestable.marks 0 o
  let b := Tail.model.prestable.marks 1 o
  intro h
  have he : f a = f b := h (Set.mem_range_self _) (Set.mem_range_self _)
  exact Set.disjoint_left.mp (Tail.model.prestable.disjoint (show (0 : Fin 3) ≠ 1 by decide))
    (Set.mem_range_self o) ⟨o, f.isClosedEmbedding.injective he.symm⟩

variable {X Y : Scheme.{0}} {q : X ⟶ k} {s : k ⟶ Y} {b u : k ⟶ L}
    {i : Y ⟶ X} {j : L ⟶ X} {a : Fin (n + 1) → (k ⟶ X)}

theorem impossible_tail [IsClosedImmersion j] (H : IsPushout s b i j)
    (hj : j ≫ q = π) (hu : u ≫ π = 𝟙 _) (hb : b ≫ π = 𝟙 _) (hne : u ≠ b)
    (ha : u ≫ j = a 0) (hm : ∀ t : Fin n, ∃ v, a t.succ = v ≫ i)
    (hf : Finite (MarkedFamilyIso q q a a)) : False := by
  apply finiteMarkedAutomorphisms_preclude_twoPointComponent ℂ q a j u b hu hb hne
  rintro ⟨e,he,heu,heb⟩
  have hbe : b ≫ e.inv = b := by
    rw [← heb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact heb.symm
  let f := H.desc i (e.hom ≫ j) (by rw [← Category.assoc, heb, H.w])
  let g := H.desc i (e.inv ≫ j) (by rw [← Category.assoc, hbe, H.w])
  have hfi : i ≫ f = i := H.inl_desc _ _ _
  have hfj : j ≫ f = e.hom ≫ j := H.inr_desc _ _ _
  have hgi : i ≫ g = i := H.inl_desc _ _ _
  have hgj : j ≫ g = e.inv ≫ j := H.inr_desc _ _ _
  have hfg : f ≫ g = 𝟙 _ := by
    apply H.hom_ext
    · rw [← Category.assoc,hfi,hgi,Category.comp_id]
    rw [← Category.assoc,hfj,Category.assoc,hgj,Iso.hom_inv_id_assoc,Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by
    apply H.hom_ext
    · rw [← Category.assoc,hgi,hfi,Category.comp_id]
    rw [← Category.assoc,hgj,Category.assoc,hfj,Iso.inv_hom_id_assoc,Category.comp_id]
  refine ⟨⟨⟨f,g,hfg,hgf⟩,?_,?_⟩,hfj⟩
  · change f ≫ q = q
    apply H.hom_ext
    · rw [← Category.assoc,hfi]
    rw [← Category.assoc,hfj,Category.assoc,hj,he]
  intro t
  change a t ≫ f = a t
  cases t using Fin.cases with
  | zero => rw [← ha,Category.assoc,hfj,← Category.assoc,heu]
  | succ t =>
    obtain ⟨v,hv⟩ := hm t
    rw [hv,Category.assoc,hfi]


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
