import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopBranchDescent

/-! Descent on arbitrary opens follows by gluing the local equal-branch functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

open Opposite
local notation "res" => openCoefficientRestriction
local notation "J" => P.j.opensRange

theorem local_image (U : P.Y.Opens) (t : Γ(X,P.m ⁻¹ᵁ U)) (ht : agree a b t)
    (i : U) : ∃ V : P.Y.Opens, i.val ∈ V ∧
      ∃ h : V ≤ U, ∃ y, P.m.app V y = res (P.m.preimage_mono h) t := by
  by_cases he : i.val = P.origin
  · obtain ⟨f,hf,hi⟩ := (isAffineOpen_opensRange P.j).exists_basicOpen_le i
      (show i.val ∈ J by rw [he]; exact ⟨_,rfl⟩)
    exact ⟨_,hi,hf,P.basic_image f (he ▸ hi) _ (agree_res _ ht)⟩
  obtain ⟨V,hV,hi,h⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ P.w.opensRange) (x := i.val) ⟨i.property,(P.mem_off _).mpr he⟩
  have hn : P.origin ∉ V := fun hx => ((P.mem_off _).mp (h hx).2) rfl
  let _ := P.away_app hV hn
  exact ⟨_,hi,h.trans inf_le_left,(ConcreteCategory.bijective_of_isIso (P.m.app V)).surjective _⟩

theorem image [IsReduced P.Y] (U : P.Y.Opens) (t : Γ(X,P.m ⁻¹ᵁ U)) (ht : agree a b t) :
    ∃ y, P.m.app U y = t := by
  let _ := P.onto
  let _ := P.finite
  let _ : IsSchemeTheoreticallyDominant P.m := .of_isDominant P.m
  choose V hi h y hy using P.local_image U t ht
  have hc : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hi _⟩
  have he : TopCat.Presheaf.IsCompatible P.Y.presheaf V y := by
    intro i j
    change res (inf_le_left : V i ⊓ V j ≤ V i) (y i) =
      res (inf_le_right : V i ⊓ V j ≤ V j) (y j)
    apply P.m.app_injective (V i ⊓ V j)
    rw [← res_pull,← res_pull,hy,hy,← RingHom.comp_apply,
      ← openCoefficientRestriction_trans,← RingHom.comp_apply,← openCoefficientRestriction_trans]
  obtain ⟨s,hs,_⟩ := P.Y.sheaf.existsUnique_gluing' V U (fun i => homOfLE (h i)) hc y he
  refine ⟨s,?_⟩
  have hc' : P.m ⁻¹ᵁ U ≤ ⨆ i, P.m ⁻¹ᵁ V i :=
    fun x hx => Opens.mem_iSup.mpr ⟨⟨P.m x,hx⟩,hi _⟩
  apply X.sheaf.eq_of_locally_eq' (fun i => P.m ⁻¹ᵁ V i) _
    (fun i => homOfLE (P.m.preimage_mono (h i))) hc'
  intro i
  change res (P.m.preimage_mono (h i)) (P.m.app U s) = res (P.m.preimage_mono (h i)) t
  have hh : res (h i) s = y i := hs i
  rw [res_pull _ (h i),hh,hy]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
