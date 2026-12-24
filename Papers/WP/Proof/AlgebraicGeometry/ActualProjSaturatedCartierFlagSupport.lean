import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierFlag
import Papers.WP.Proof.AlgebraicGeometry.ActualProjNonemptyHomogeneousCut
import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveFiniteClosedCutCycle
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedGroundField

/-! The original fixed-degree sections recover the exact support of the
iterated saturated Cartier flag and force its terminal cycle to have positive degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u

set_option maxHeartbeats 1000000 in
-- The recursive step elaborates two successive quotient gradings and homogeneous lifts.
/-- The terminal immersion has the common zero set of precisely one original
degree-`d` section for each actual Cartier step. -/
theorem exists_actualProj_saturatedCartierFlag_with_original_support
    {K : Type u} [Field K] [Infinite K] {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∀ {A : Type u} [CommRing A] [Algebra K A] [IsNoetherianRing A]
      (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)],
      (∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A)) →
      topologicalKrullDim (Proj 𝒜) ≤ n →
      ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d)),
        ActualSchemeCartierFlag n i ∧ topologicalKrullDim Y ≤ 0 ∧ L.length = n ∧
          Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} := by
  classical
  induction n with
  | zero =>
    intro A _ _ _ 𝒜 _ _ _ hDim
    refine ⟨Proj 𝒜, 𝟙 _, [], .nil _, by simpa only [Nat.cast_zero] using hDim, rfl, ?_⟩
    ext x
    change x ∈ Set.range (𝟙 (Proj 𝒜)) ↔
      ∀ a ∈ ([] : List (𝒜 d)), x ∉ Proj.basicOpen 𝒜 (a : A)
    constructor
    · intro _ a ha
      cases ha
    · intro _
      exact ⟨x, rfl⟩
  | succ n ih =>
    intro A _ _ _ 𝒜 _ _ hBase hDim
    obtain ⟨s, hClosed, hNoeth, hDrop, hCartier, hRange, hBaseResidual⟩ :=
      exists_actualProj_saturatedCartier_residual 𝒜 hd hBase hDim
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let T := actualHomogeneousQuotientLinearGrade G J
    let q' := actualHomogeneousQuotientLinearMk G J
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    let : NoetherianSpace (Proj T) := hNoeth
    have hBaseT (x : Proj T) : ∃ a : T d, x ∈ Proj.basicOpen T a.val := by
      obtain ⟨a, ha⟩ := hBaseResidual x
      exact ⟨⟨q' (q a.val), q'.2 (q.2 a.property)⟩, ha⟩
    have hDimT : topologicalKrullDim (Proj T) ≤ n :=
      ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_succ] using hDrop)
    obtain ⟨Y, j, M, hFlag, hZero, hLen, hRangeJ⟩ := ih T hBaseT hDimT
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
      have hPre : i ⁻¹ᵁ Proj.basicOpen 𝒜 (lift t : A) =
          Proj.basicOpen T (q' (q (lift t : A))) :=
        actualProjSaturatedResidual_preimage_basicOpen 𝒜 s (lift t : A)
      change p ∈ Proj.basicOpen T t.val ↔ p ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (lift t : A)
      rw [hPre, hLift t]
    refine ⟨Y, j ≫ i, s :: M.map lift, .cons i j hClosed hCartier hFlag, hZero, ?_, ?_⟩
    · rw [List.length_cons, List.length_map, hLen]
    · ext x
      change x ∈ Set.range (j ≫ i) ↔
        ∀ a ∈ s :: M.map lift, x ∉ Proj.basicOpen 𝒜 (a : A)
      constructor
      · rintro ⟨y, rfl⟩ a ha
        change i (j y) ∉ Proj.basicOpen 𝒜 (a : A)
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (Set.ext_iff.mp hRange (i (j y))).mp (Set.mem_range_self (j y))
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
          have hNot : j y ∉ Proj.basicOpen T t.val :=
            ((Set.ext_iff.mp hRangeJ (j y)).mp (Set.mem_range_self y)) t ht
          exact (hOpen (j y) t).not.mp hNot
      · intro hAll
        have hx : x ∈ Set.range i :=
          (Set.ext_iff.mp hRange x).mpr (hAll s (List.mem_cons.mpr (Or.inl rfl)))
        obtain ⟨p, hp⟩ := hx
        have hP : p ∈ Set.range j := by
          apply (Set.ext_iff.mp hRangeJ p).mpr
          intro t ht hOpenP
          have hxNot := hAll (lift t)
            (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)))
          exact hxNot (hp ▸ (hOpen p t).mp hOpenP)
        obtain ⟨z, hz⟩ := hP
        exact ⟨z, by
          change i (j z) = x
          rw [hz, hp]⟩

/-- For a proper Proj of dimension `n`, the `n` Cartier cuts have a
nonempty finite terminal scheme. The degree is that of its intrinsic
scheme-theoretic zero cycle on the original Proj. -/
theorem exists_actualProj_saturatedCartierFlag_positive_cycle
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {d n : ℕ} (hd : 0 < d)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) = n) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d))
        (hFlag : ActualSchemeCartierFlag n i),
      L.length = n ∧ Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} ∧
      Nonempty Y ∧ ∃ hFinite : IsFinite (i ≫ p),
        letI : IsClosedImmersion i := hFlag.isClosedImmersion
        letI : IsFinite (i ≫ p) := hFinite
        0 < actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  obtain ⟨Y, i, L, hFlag, hZero, hLen, hRange⟩ :=
    exists_actualProj_saturatedCartierFlag_with_original_support hd n 𝒜 hBase hDim.le
  let : IsDomain (𝒜 0) := (actualGradedDegreeZero_equivGroundField 𝒜 hConst).toMulEquiv.isDomain K
  have hUnit : ∀ a ∈ 𝒜 0, a ≠ (0 : A) → IsUnit a :=
    fun _ ha hna => actualGradedDegreeZero_nonzero_isUnit 𝒜 hConst ha hna
  let L₀ : List A := List.map (fun s : 𝒜 d => s.val) L
  have hL : ∀ a ∈ L₀, ∃ e : ℕ, 0 < e ∧ a ∈ 𝒜 e := by
    intro a ha
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨d, hd, s.property⟩
  have hLength : L₀.length = n := by simpa only [L₀, List.length_map] using hLen
  have hSize : L₀.length ≤ topologicalKrullDim (Proj 𝒜) := by rw [hLength, hDim]
  obtain ⟨x, hx⟩ := exists_actualProj_point_on_homogeneous_cut 𝒜 hUnit L₀ hL hSize
  have hxRange : x ∈ Set.range i :=
    (Set.ext_iff.mp hRange x).mpr (fun s hs => hx (s : A) (List.mem_map.mpr ⟨s, hs, rfl⟩))
  obtain ⟨y, _⟩ := hxRange
  let : Nonempty Y := ⟨y⟩
  let : IsClosedImmersion i := hFlag.isClosedImmersion
  let g := i ≫ p
  let : IsProper g := inferInstanceAs (IsProper (i ≫ p))
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsLocallyArtinian Y := IsLocallyArtinian.of_topologicalKrullDim_le_zero hZero
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  let : Finite Y := finite_of_compact_of_discrete
  let : LocallyQuasiFinite g :=
    LocallyQuasiFinite.of_finite_preimage_singleton g fun _ => Set.toFinite _
  let : IsFinite (i ≫ p) := IsFinite.of_isProper_of_locallyQuasiFinite g
  exact ⟨Y, i, L, hFlag, hLen, hRange, inferInstance, inferInstance,
    actualFiniteClosedSubschemeCycle_degree_pos i p⟩

end WP.AlgebraicGeometry
