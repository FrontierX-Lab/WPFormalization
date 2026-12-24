import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusOneCompactParameters

/-! Simultaneous marked frames on a finite affine refinement, preserving
the image in every comparison with an actual test family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

open WP.Geometry.SectionConormal

theorem exists_finite_marked_frame_cover [CompactSpace S] :
    ∃ (J : Type) (_ : Fintype J) (V : J → Scheme.{0}) (t : ∀ j, V j ⟶ S),
      (∀ j, IsAffine (V j)) ∧ (∀ j, IsOpenImmersion (t j)) ∧
      (∀ x : S, ∃ j, x ∈ Set.range (t j)) ∧
      ∀ j, Nonempty (∀ k, unit (V j) ≅ markedCotangent (cartesianStableFamily F (t j)) k) := by
  classical
  choose U hU hx ht using fun x => exists_simultaneous_marked_frames F x
  obtain ⟨s, hs⟩ := (isCompact_univ (X := S)).elim_finite_subcover
    (fun i => (U i).carrier) (fun i => (U i).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨↥s, inferInstance, fun j => Spec Γ(S, U j.val), fun j => (hU j.val).fromSpec,
    fun _ => inferInstance, fun _ => inferInstance, ?_, fun j => ht j.val⟩
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨h, hx'⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i, h⟩, (hU i).range_fromSpec.symm ▸ hx'⟩

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)

theorem restrictRight_etale (t : V ⟶ S) [IsOpenImmersion t] [Etale C.left] :
    Etale (C.restrictRight t).left := by
  change Etale (pullback.fst C.right t ≫ C.left)
  infer_instance

theorem restrictRight_range {J : Type} {V : J → Scheme.{0}} (t : ∀ j, V j ⟶ S)
    (h : ∀ x : S, ∃ j, x ∈ Set.range (t j)) :
    (⋃ j, Set.range (C.restrictRight (t j)).left) = Set.range C.left := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨pullback.fst C.right (t j) z, rfl⟩
  rintro ⟨z, rfl⟩
  obtain ⟨j, hj⟩ := h (C.right z)
  have hz : z ∈ Set.range (pullback.fst C.right (t j)) := by
    rw [Scheme.Pullback.range_fst]
    exact hj
  obtain ⟨w, rfl⟩ := hz
  exact Set.mem_iUnion.mpr ⟨j, w, rfl⟩

end MarkedChartSpan

end WP.AlgebraicGeometry.MarkedCurves
