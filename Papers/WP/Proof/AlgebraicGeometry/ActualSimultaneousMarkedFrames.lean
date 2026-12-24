import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedComplexCotangentClasses

/-! Every actual stable family admits a common affine neighborhood for
all of its marked frames, including when the list of marks is empty. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

theorem exists_simultaneous_marked_frames (x : S) :
    ∃ (W : S.Opens) (hW : IsAffineOpen W), x ∈ W ∧
      Nonempty (∀ j : Fin n, unit (Spec Γ(S, W)) ≅
        markedCotangent (cartesianStableFamily F hW.fromSpec) j) := by
  choose U hU hx ht using fun j => stableMarkedCotangent_locallyTrivial F j x
  let V : Set S := ⋂ j, (U j : Set S)
  have hv : x ∈ V := Set.mem_iInter.mpr hx
  have ho : IsOpen V := isOpen_iInter_of_finite (fun j => (U j).isOpen)
  obtain ⟨_, ⟨W, hW, rfl⟩, hw, hle⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hv ho
  refine ⟨W, hW, hw, ⟨fun j => ?_⟩⟩
  have hs : Set.range hW.fromSpec ⊆ Set.range (hU j).fromSpec := by
    rw [hW.range_fromSpec, (hU j).range_fromSpec]
    exact hle.trans (Set.iInter_subset _ j)
  let f := IsOpenImmersion.lift (hU j).fromSpec hW.fromSpec hs
  have he : f ≫ (hU j).fromSpec = hW.fromSpec := IsOpenImmersion.lift_fac _ _ hs
  letI := stableMarkedCotangent_baseChangeMap_isIso F hW.fromSpec j
  exact framePullback f (ht j).some.symm ≪≫
    (Scheme.Modules.pullbackComp f (hU j).fromSpec).app (markedCotangent F j) ≪≫
    (Scheme.Modules.pullbackCongr he).app (markedCotangent F j) ≪≫
    asIso (stableMarkedCotangent_baseChangeMap F hW.fromSpec j)

end WP.AlgebraicGeometry.MarkedCurves
