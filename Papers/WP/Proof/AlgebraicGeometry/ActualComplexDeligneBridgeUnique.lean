import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeLift

/-! The partial normalization obtained by retaining the complementary components. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

namespace Bridge

variable {Y X Z E : Scheme.{0}} {q : Y ⟶ k} {s : k ⟶ Y} {r : X ⟶ Y} {c : Z ⟶ Y}

structure Retained (q : Y ⟶ k) (s : k ⟶ Y) (r : X ⟶ Y) : Prop where
  finite : IsFinite r
  away : Away r s
  onto : OntoOff r s
  general : General r s
  regular : ∀ x, r x ∈ Set.range s → SmoothAt (r ≫ q) x

theorem General.dense (h : General c s) : Dense (c ⁻¹' (Set.range s)ᶜ) :=
  Dense.mono (fun _ hx => h ⟨_, hx⟩) (dense_iff_closure_eq.mpr genericPoints.closure)

variable [IsClosedImmersion s]

theorem cancel_away [IsReduced Z] [IsSeparated r] (h : Away r s)
    (a b : Z ⟶ X) (ha : a ≫ r = c) (hb : b ≫ r = c)
    (hd : Dense (c ⁻¹' (Set.range s)ᶜ)) : a = b := by
  let U : Z.Opens :=
    ⟨c ⁻¹' (Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl.preimage c.continuous⟩
  have : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  apply ext_of_isDominant_of_isSeparated r (ha.trans hb.symm) U.ι
  apply h
  · rw [Category.assoc, Category.assoc, ha, hb]
  intro w
  rw [← Scheme.Hom.comp_apply, Category.assoc, ha]
  exact w.property

namespace Retained

variable (H : Retained q s r)

theorem lift [IsReduced Z] [IsNoetherian Z] (G : Retained q s c) (H : Retained q s r) :
    ∃ u, u ≫ r = c := by
  let p := c ≫ q
  let U := actualNodalSmoothComplement p
  let V : Z.Opens :=
    ⟨c ⁻¹' (Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl.preimage c.continuous⟩
  have hc : Set.range U.ι ∪ Set.range V.ι = Set.univ := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : c x ∈ Set.range s
    · left
      change x ∉ Set.range (actualNodalSingularι p)
      rw [actualNodalSingularι_range]
      exact fun hn => hn (G.regular x hx)
    exact Or.inr hx
  have := H.finite
  obtain ⟨a, ha⟩ := H.onto _ G.general.off
  obtain ⟨u, hu⟩ := smooth_lift p a ha
  obtain ⟨v, hv⟩ := H.onto (V.ι ≫ c) (fun w => w.property)
  let l := Z.homOfLE (show U ⊓ V ≤ U from inf_le_left)
  let t := Z.homOfLE (show U ⊓ V ≤ V from inf_le_right)
  have hl : l ≫ U.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have ht : t ≫ V.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have hh : l ≫ u = t ≫ v := by
    apply H.away
    · rw [Category.assoc, Category.assoc, hu, hv, ← Category.assoc, ← Category.assoc t, hl, ht]
    intro x
    rw [← Scheme.Hom.comp_apply, Category.assoc, hu, ← Category.assoc, hl]
    exact x.property.2
  obtain ⟨m, hm, hm'⟩ := Clutch.Loop.glue _ _ hc (isPullback_opens_inf U V) u v hh
  refine ⟨m, Clutch.Loop.ext _ _ hc ?_ ?_⟩
  · rw [← Category.assoc, hm, hu]
  rw [← Category.assoc, hm', hv]

include H in
theorem iso [IsReduced Z] [IsNoetherian Z] [IsReduced X] [IsNoetherian X]
    (G : Retained q s c) : ∃ a : X ≅ Z, a.hom ≫ c = r := by
  obtain ⟨a, ha⟩ := H.lift G
  obtain ⟨b, hb⟩ := G.lift H
  have := H.finite
  have := G.finite
  have hab : a ≫ b = 𝟙 _ := cancel_away H.away _ _
    (by rw [Category.assoc, hb, ha]) (Category.id_comp _) H.general.dense
  have hba : b ≫ a = 𝟙 _ := cancel_away G.away _ _
    (by rw [Category.assoc, ha, hb]) (Category.id_comp _) G.general.dense
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

end Retained

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
