import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierFlag
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierSpecifiedResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedFinitePointAvoidance

/-! An actual fixed-degree Cartier flag can be moved off a lower-dimensional
closed subset, as needed to cut in a cover's common finite flat locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u

set_option maxHeartbeats 1200000 in
-- The inductive step elaborates both graded quotient schemes and transports their structure.
/-- Choose the actual Cartier equations simultaneously with avoidance of a
closed subset. The exact terminal support consists of the common zeros of
the specified number of original homogeneous sections of one fixed degree. -/
theorem exists_actualProj_moving_saturatedCartierFlag
    {K : Type u} [Field K] [Infinite K] {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∀ {A : Type u} [CommRing A] [Algebra K A] [IsNoetherianRing A]
      (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)],
      (∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A)) →
      ∀ {C : Set (Proj 𝒜)}, IsClosed C →
      topologicalKrullDim (Proj 𝒜) ≤ n → topologicalKrullDim C < n →
      ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d)),
        ActualSchemeCartierFlag n i ∧ topologicalKrullDim Y ≤ 0 ∧ L.length = n ∧
          Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} ∧
          Disjoint (Set.range i) C := by
  classical
  induction n with
  | zero =>
    intro A _ _ _ 𝒜 _ _ _ C _ hDim hBad
    have hEmpty : C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let y : C := ⟨x, hx⟩
      let Z : IrreducibleCloseds C :=
        ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
      let p : LTSeries (IrreducibleCloseds C) := RelSeries.singleton _ Z
      exact (Nat.lt_irrefl 0) (Order.krullDim_lt_coe_iff.mp hBad p)
    refine ⟨Proj 𝒜, 𝟙 _, [], .nil _, by simpa only [Nat.cast_zero] using hDim, rfl, ?_, ?_⟩
    · ext x
      change x ∈ Set.range (𝟙 (Proj 𝒜)) ↔ ∀ a ∈ ([] : List (𝒜 d)), x ∉ Proj.basicOpen 𝒜 (a : A)
      constructor
      · intro _ a ha
        cases ha
      · intro _
        exact ⟨x, rfl⟩
    · rw [hEmpty]
      simp
  | succ n ih =>
    intro A _ _ _ 𝒜 _ _ hBase C hC hDim hBad
    have hBadLe : topologicalKrullDim C ≤ n := ENat.WithBot.lt_add_one_iff.mp
      (by simpa only [Nat.cast_succ] using hBad)
    have hDimUniv : topologicalKrullDim (Set.univ : Set (Proj 𝒜)) ≤ (n + 1 : ℕ) :=
      IsInducing.subtypeVal.topologicalKrullDim_le.trans hDim
    obtain ⟨s, hReg, _, hDrop, hCutBad⟩ :=
      exists_actualProj_regularCut_after_saturation_avoids_and_decreases_two 𝒜
        (P := Empty) (fun t => t.elim) hBase isClosed_univ hC hDimUniv hBadLe
    obtain ⟨hClosed, hCartier, hRange, hBaseT⟩ :=
      actualProjSaturatedResidual_specifiedCartier 𝒜 s hd hReg hBase
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let T := actualHomogeneousQuotientLinearGrade G J
    let q' := actualHomogeneousQuotientLinearMk G J
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    have hClosedI : IsClosedImmersion i := hClosed
    let : NoetherianSpace (Proj T) := hClosedI.isClosedEmbedding.isInducing.noetherianSpace
    let toUniv (x : Proj T) : i ⁻¹' (Set.univ : Set (Proj 𝒜)) := ⟨x, Set.mem_univ _⟩
    have hToUniv : IsInducing toUniv :=
      (IsInducing.subtypeVal.of_comp_iff (f := toUniv)).mp IsInducing.id
    have hDimT : topologicalKrullDim (Proj T) ≤ n := by
      apply ENat.WithBot.lt_add_one_iff.mp
      have hL := actualProjSaturatedResidual_preimage_dimension_le 𝒜 s
        (C := Set.univ) hClosedI hRange
      simpa only [Nat.cast_succ] using hToUniv.topologicalKrullDim_le.trans_lt (hL.trans_lt hDrop)
    have hBadT : topologicalKrullDim (i ⁻¹' C) < n :=
      (actualProjSaturatedResidual_preimage_dimension_le 𝒜 s hClosedI hRange).trans_lt hCutBad
    obtain ⟨Y, j, M, hFlag, hZero, hLen, hRangeJ, hAvoid⟩ :=
      ih T hBaseT (hC.preimage i.continuous) hDimT hBadT
    let f := q'.comp q
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hq' : Function.Surjective q' := Ideal.Quotient.mk_surjective
    have hf : Function.Surjective f := hq'.comp hq
    have hPreimage (t : T d) : ∃ a : 𝒜 d, q' (q (a : A)) = t.val := by
      obtain ⟨r, hr⟩ := hf t.val
      refine ⟨DirectSum.decompose 𝒜 r d, ?_⟩
      change f (DirectSum.decompose 𝒜 r d : A) = t.val
      rw [f.map_directSumDecompose, hr, DirectSum.decompose_of_mem_same T t.property]
    let lift (t : T d) : 𝒜 d := Classical.choose (hPreimage t)
    have hLift (t : T d) : q' (q (lift t : A)) = t.val := Classical.choose_spec (hPreimage t)
    have hOpen (p : Proj T) (t : T d) :
        p ∈ Proj.basicOpen T t.val ↔ i p ∈ Proj.basicOpen 𝒜 (lift t : A) := by
      have hPre : i ⁻¹ᵁ Proj.basicOpen 𝒜 (lift t : A) = Proj.basicOpen T (q' (q (lift t : A))) :=
        actualProjSaturatedResidual_preimage_basicOpen 𝒜 s (lift t : A)
      change p ∈ Proj.basicOpen T t.val ↔ p ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (lift t : A)
      rw [hPre, hLift t]
    refine ⟨Y, j ≫ i, s :: M.map lift, .cons i j hClosedI hCartier hFlag, hZero, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_map, hLen]
    · ext x
      change x ∈ Set.range (j ≫ i) ↔ ∀ a ∈ s :: M.map lift, x ∉ Proj.basicOpen 𝒜 (a : A)
      constructor
      · rintro ⟨y, rfl⟩ a ha
        change i (j y) ∉ Proj.basicOpen 𝒜 (a : A)
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (Set.ext_iff.mp hRange (i (j y))).mp (Set.mem_range_self (j y))
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
          have hNot := ((Set.ext_iff.mp hRangeJ (j y)).mp (Set.mem_range_self y)) t ht
          exact (hOpen (j y) t).not.mp hNot
      · intro hAll
        obtain ⟨p, hp⟩ := (Set.ext_iff.mp hRange x).mpr
          (hAll s (List.mem_cons.mpr (Or.inl rfl)))
        have hP : p ∈ Set.range j := by
          apply (Set.ext_iff.mp hRangeJ p).mpr
          intro t ht hOpenP
          have hxNot := hAll (lift t) (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)))
          exact hxNot (hp ▸ (hOpen p t).mp hOpenP)
        obtain ⟨z, hz⟩ := hP
        exact ⟨z, by
          change i (j z) = x
          rw [hz, hp]⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨y, rfl⟩ hy
      change i (j y) ∈ C at hy
      exact Set.disjoint_left.mp hAvoid (Set.mem_range_self y) hy

end WP.AlgebraicGeometry
