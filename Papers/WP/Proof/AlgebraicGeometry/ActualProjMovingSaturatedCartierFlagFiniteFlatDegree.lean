import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlag
import Papers.WP.Proof.AlgebraicGeometry.ActualProjNonemptyHomogeneousCut
import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveFiniteClosedCutCycle
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedGroundField
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatClosedCutCycleProjection

/-! The actual moving Cartier flag has a positive finite terminal cycle.
A finite flat cover pulls back that very closed subscheme and scales its
cycle and degree by the cover's common rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

universe u

/-- The actual moving flag ends in a nonempty finite closed cut whose
intrinsic degree is positive. The original homogeneous equations are
recorded on the original Proj, including their common zero set. -/
theorem exists_actualProj_moving_saturatedCartierFlag_positive_cycle
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {d n : ℕ} (hd : 0 < d)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    {C : Set (Proj 𝒜)} (hC : IsClosed C)
    (hDim : topologicalKrullDim (Proj 𝒜) = n) (hBad : topologicalKrullDim C < n) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d))
        (hFlag : ActualSchemeCartierFlag n i),
      L.length = n ∧ Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} ∧
      Disjoint (Set.range i) C ∧ Nonempty Y ∧ ∃ hFinite : IsFinite (i ≫ p),
        letI : IsClosedImmersion i := hFlag.isClosedImmersion
        letI : IsFinite (i ≫ p) := hFinite
        0 < actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  obtain ⟨Y, i, L, hFlag, hZero, hLen, hRange, hAvoid⟩ :=
    exists_actualProj_moving_saturatedCartierFlag hd n 𝒜 hBase hC hDim.le hBad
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
  exact ⟨Y, i, L, hFlag, hLen, hRange, hAvoid, inferInstance, inferInstance,
    actualFiniteClosedSubschemeCycle_degree_pos i p⟩

/-- A positive intrinsic cycle degree supplies a point of the very same
finite closed subscheme. -/
theorem actualFiniteClosedSubscheme_nonempty_of_degree_pos
    {K : Type u} [Field K] {Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsFinite (i ≫ p)]
    (h : 0 < actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p)) :
    Nonempty Z := by
  by_contra hz
  let : IsEmpty Z := not_nonempty_iff.mp hz
  have hZero : actualFiniteSchemeFundamentalCycle (i ≫ p) = 0 := by
    ext z
    exact isEmptyElim z
  rw [actualFiniteClosedSubschemeCycle, hZero, map_zero, map_zero] at h
  exact (lt_irrefl 0) h

/-- Under an actual finite flat cover, the terminal immersion of the
moving saturated flag has its literal kernel pulled back. Both degrees
are positive, and proper pushforward scales the actual cycle. -/
theorem exists_actualProj_moving_saturatedCartierFlag_finiteFlat_degree
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    [IsLocallyNoetherian (Proj 𝒜)] [PreconnectedSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {d n : ℕ} (hd : 0 < d)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    {C : Set (Proj 𝒜)} (hC : IsClosed C)
    (hDim : topologicalKrullDim (Proj 𝒜) = n) (hBad : topologicalKrullDim C < n)
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Proj 𝒜) [IsFinite f] [Flat f] :
    ∃ r : ℕ, 0 < r ∧ (∀ y : Proj 𝒜, f.finrank y = r) ∧
      ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d))
          (hFlag : ActualSchemeCartierFlag n i),
        L.length = n ∧ Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} ∧
        Disjoint (Set.range i) C ∧ Nonempty Y ∧ Nonempty (pullback f i : Scheme.{u}) ∧
        ∃ (hFinite : IsFinite (i ≫ p)) (hImageFinite : IsFinite (pullback.fst f i ≫ f ≫ p)),
          letI : IsClosedImmersion i := hFlag.isClosedImmersion
          let a := pullback.fst f i
          letI : IsClosedImmersion a :=
            MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
          letI : IsFinite (i ≫ p) := hFinite
          letI : IsFinite (a ≫ f ≫ p) := hImageFinite
          let c := actualFiniteClosedSubschemeCycle i p
          let cImage := actualFiniteClosedSubschemeCycle a (f ≫ p)
          a.ker = i.ker.comap f ∧
            0 < actualProperCycleDegree p c ∧
            actualProperCyclePushforward f cImage = (r : ℤ) • c ∧
            actualProperCycleDegree (f ≫ p) cImage = (r : ℤ) * actualProperCycleDegree p c ∧
            0 < actualProperCycleDegree (f ≫ p) cImage := by
  obtain ⟨r, hRankPos, hRank, _⟩ := exists_actualFiniteFlatCover_positiveRank f
  obtain ⟨Y, i, L, hFlag, hLen, hRange, hAvoid, hNonempty, hFinite, hPositive⟩ :=
    exists_actualProj_moving_saturatedCartierFlag_positive_cycle 𝒜 p hd hConst hBase hC hDim hBad
  let : IsClosedImmersion i := hFlag.isClosedImmersion
  let : IsFinite (i ≫ p) := hFinite
  let a := pullback.fst f i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
  let : IsFinite (pullback.snd f i) :=
    MorphismProperty.pullback_snd (P := @IsFinite) f i inferInstance
  let hImageFinite : IsFinite (a ≫ f ≫ p) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  let : IsFinite (a ≫ f ≫ p) := hImageFinite
  have hPush := actualFiniteClosedSubschemeCycle_pullback_pushforward i p f r hRank
  have hDegree := actualFiniteClosedSubschemeCycle_pullback_degree i p f r hRank
  have hImagePos : 0 <
      actualProperCycleDegree (f ≫ p) (actualFiniteClosedSubschemeCycle a (f ≫ p)) := by
    rw [hDegree]
    exact mul_pos (Int.natCast_pos.mpr hRankPos) hPositive
  exact ⟨r, hRankPos, hRank, Y, i, L, hFlag, hLen, hRange, hAvoid, hNonempty,
    actualFiniteClosedSubscheme_nonempty_of_degree_pos a (f ≫ p) hImagePos,
    hFinite, hImageFinite, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f,
    hPositive, hPush, hDegree, hImagePos⟩

end WP.AlgebraicGeometry
