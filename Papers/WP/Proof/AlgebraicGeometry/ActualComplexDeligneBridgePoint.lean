import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeBranches

/-! The special fibre at a node cannot be the new mark alone. -/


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

theorem smooth_mark {g n : ℕ} (F : StableMarkedCurveFamily k g n) (a : Fin n) :
    SmoothAt F.prestable.projection (F.prestable.marks a o) := by
  have := F.prestable.proper
  let x := F.prestable.marks a o
  let D : IrreducibleComponent F.prestable.curve :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
  exact (actualStableFieldMark_lift_on_normalizedComponent F a D mem_irreducibleComponent).2

theorem point_impossible [IsNoetherian Y] [IsReduced Y] [LocallyOfFiniteType q]
    [IsNoetherian Z] [IsReduced Z] [IsClosedImmersion s] [IsProper c] [Surjective c]
    (hy : AtWorstNodal q) (hz : AtWorstNodal (c ≫ q)) (hs : s ≫ q = 𝟙 _)
    (he : ¬ SmoothAt q (s o)) (hc : Away c s)
    (m : k ⟶ Z) [IsClosedImmersion m] (hm : SmoothAt (c ≫ q) (m o))
    (H : IsPullback m (𝟙 _) c s) : False := by
  have ht : Set.range m = {m o} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact congrArg m (Subsingleton.elim w o)
    rintro rfl
    exact Set.mem_range_self _
  have hf : c ⁻¹' Set.range s = {m o} := (Set.ext (fibre_range H)).trans ht
  have hr : Retained q s c := by
    refine ⟨finite_of_away hc (hf ▸ Set.finite_singleton _), hc, ontoOff_of_away hc, ?_, ?_⟩
    · intro x hx
      have h : x.val ∈ c ⁻¹' Set.range s := hx
      rw [hf] at h
      exact actualNodalGenericPoints_avoid_closed _ hz _ (ht ▸ m.isClosedEmbedding.isClosed_range)
        x h
    intro z h
    have h' : z ∈ c ⁻¹' Set.range s := h
    rw [hf, Set.mem_singleton_iff] at h'
    rwa [h']
  obtain ⟨e⟩ := hr.two hy hz hs he
  have hx (a : Branches c s) : a.val = m := by
    let w := H.lift a.val (𝟙 _) (a.property.trans (Category.id_comp _).symm)
    have hw : w ≫ 𝟙 _ = 𝟙 _ := H.lift_snd _ _ _
    rw [Category.comp_id] at hw
    have hu : w ≫ m = a.val := H.lift_fst _ _ _
    rw [hw, Category.id_comp] at hu
    exact hu.symm
  exact Bool.false_ne_true (e.injective (Subtype.ext ((hx _).trans (hx _).symm)))

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
