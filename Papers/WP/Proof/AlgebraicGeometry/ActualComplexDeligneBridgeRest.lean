import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeComplement

/-! The complementary components form the partial normalization. -/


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

theorem cover_rest {T : Set Z} (i : X ⟶ Z) (hi : Set.range i = otherComponentSet T) :
    Set.range i ∪ T = Set.univ := by
  rw [hi]
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : irreducibleComponent x = T
  · exact Or.inr (h ▸ mem_irreducibleComponent)
  exact Or.inl ⟨_, irreducibleComponent_mem_irreducibleComponents x, h, mem_irreducibleComponent⟩

theorem fibre_range {j : E ⟶ Z} {p : E ⟶ k} (H : IsPullback j p c s) (z : Z) :
    c z ∈ Set.range s ↔ z ∈ Set.range j := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu, _⟩ := Scheme.exists_preimage_of_isPullback H z w hw.symm
    exact ⟨u, hu⟩
  rintro ⟨w, rfl⟩
  exact ⟨p w, congrArg (fun f : E ⟶ Y => f w) H.w.symm⟩

theorem retained_rest [IsReduced Y] [IsClosedImmersion s] [IsReduced Z] [IsNoetherian Z]
    [IsProper c] [Surjective c] [IsReduced X] [IsNoetherian X]
    {g : ℕ} (hZ : PrestableFieldFibre (c ≫ q) g)
    (h : Away c s) (i : X ⟶ Z) [IsClosedImmersion i]
    (T : Set Z) (ht : T ∈ irreducibleComponents Z)
    (hf : ∀ z, c z ∈ Set.range s ↔ z ∈ T) (hi : Set.range i = otherComponentSet T) :
    Retained q s (i ≫ c) := by
  have := hZ.proper
  have ho := cover_rest i hi
  have h' : Away (i ≫ c) s := by
    intro W a b he ha
    apply (cancel_mono i).mp
    exact h _ _ (by rw [Category.assoc, Category.assoc, he]) ha
  have hm : (i ≫ c) ⁻¹' Set.range s ⊆ i ⁻¹' irreducibleComponentOverlap Z := by
    intro x hx
    obtain ⟨V, hv, hne, hxv⟩ := (show i x ∈ otherComponentSet T from hi ▸ Set.mem_range_self x)
    exact ⟨⟨V, hv⟩, ⟨T, ht⟩, fun e => hne (congrArg Subtype.val e), hxv, (hf _).mp hx⟩
  obtain ⟨_, hfin, hc⟩ := actual_prestable_fibre_finite_componentOverlaps hZ
  have hn := Clutch.Detach.nodal (c ≫ q) i hZ.nodal T ht hi ho
  refine ⟨finite_of_away h' ((hfin.preimage i.isClosedEmbedding.injective.injOn).subset hm),
    h', onto_rest (ontoOff_of_away h) i ?_, ?_, ?_⟩
  · intro z hz
    exact (Set.eq_univ_iff_forall.mp ho z).resolve_right fun e => hz ((hf _).mpr e)
  · intro x hx
    have he : i ⁻¹' {i x.val} = {x.val} := by
      ext t
      exact i.isClosedEmbedding.injective.eq_iff
    have hh : IsClosed ({x.val} : Set X) :=
      he ▸ (hc _ (hm hx)).preimage i.continuous
    exact actualNodalGenericPoints_avoid_closed _ hn _ hh x rfl
  intro x hx
  rw [Category.assoc]
  exact Clutch.Detach.smooth_intersection (c ≫ q) i hZ.nodal T ht hi x ((hf _).mp hx)

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
