import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlagFiniteFlatDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualProperGenericFiniteFlatOpen

/-! A single finite flat open of a proper morphism controls the entire
pushforward of finitely many prescribed-degree moving Cartier cycles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

namespace WP.AlgebraicGeometry

universe u v

section Projection

variable {K : Type u} [Field K] {X Y Z U P : Scheme.{u}}

/-- Only the inverse image of this actual cut must be finite flat. Its
proper pushforward scales every ambient coefficient by the cut rank. -/
theorem actualFiniteClosedSubschemeCycle_pullback_pushforward_on_cut
    (i : Z ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] (f : X ⟶ Y) [IsProper f] [IsFinite (pullback.snd f i)]
    [Flat (pullback.snd f i)] [IsFinite (pullback.fst f i ≫ f ≫ p)]
    (r : ℕ) (hr : ∀ z : Z, (pullback.snd f i).finrank z = r) :
    letI : IsClosedImmersion (pullback.fst f i) :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
    actualProperCyclePushforward f
        (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
      (r : ℤ) • actualFiniteClosedSubschemeCycle i p := by
  let a := pullback.fst f i
  let b := pullback.snd f i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
  have hSquare : a ≫ f = b ≫ i := pullback.condition
  have hGround : a ≫ f ≫ p = b ≫ i ≫ p := by
    rw [← Category.assoc, hSquare, Category.assoc]
  have hCycleEq (r₁ r₂ : pullback f i ⟶ Spec (CommRingCat.of K))
      [IsFinite r₁] [IsFinite r₂] (h : r₁ = r₂) :
      actualFiniteSchemeFundamentalCycle r₁ = actualFiniteSchemeFundamentalCycle r₂ := by
    subst r₂
    rfl
  have hPushEq (m n : pullback f i ⟶ Y) [IsProper m] [IsProper n] (h : m = n) :
      actualProperCyclePushforward m = actualProperCyclePushforward n := by
    subst n
    rfl
  have hPush : actualProperCyclePushforward b (actualFiniteSchemeFundamentalCycle (b ≫ i ≫ p)) =
      (r : ℤ) • actualFiniteSchemeFundamentalCycle (i ≫ p) := by
    ext z
    rw [actualFiniteSchemeFundamentalCycle_finiteFlat_projection]
    change _ * (b.finrank z : ℤ) = (r : ℤ) * _
    rw [hr z, mul_comm]
  change actualProperCyclePushforward f
      (actualProperCyclePushforward a (actualFiniteSchemeFundamentalCycle (a ≫ f ≫ p))) =
        (r : ℤ) • actualProperCyclePushforward i (actualFiniteSchemeFundamentalCycle (i ≫ p))
  rw [actualProperCyclePushforward_comp, hPushEq _ _ hSquare, hCycleEq _ _ hGround,
    ← actualProperCyclePushforward_comp, hPush, map_zsmul]

private theorem closedCut_cycleProjection_from_open
    (i : Z ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] (f : X ⟶ Y) [IsProper f]
    (j : U ⟶ Y) [IsOpenImmersion j] (v : P ⟶ X) (g : P ⟶ U)
    (H : IsPullback g v j f) [IsFinite g] [Flat g] (hi : Set.range i ⊆ Set.range j)
    (r : ℕ) (hr : ∀ x : U, g.finrank x = r) :
    ∃ hFinite : IsFinite (pullback.fst f i ≫ f ≫ p),
      letI : IsFinite (pullback.fst f i ≫ f ≫ p) := hFinite
      letI : IsClosedImmersion (pullback.fst f i) :=
        MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
      actualProperCyclePushforward f
          (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
        (r : ℤ) • actualFiniteClosedSubschemeCycle i p := by
  let k := IsOpenImmersion.lift j i hi
  have hk : k ≫ j = i := IsOpenImmersion.lift_fac j i hi
  let a := pullback.fst f i
  let b := pullback.snd f i
  have hs : a ≫ f = (b ≫ k) ≫ j := by
    rw [Category.assoc, hk]
    exact pullback.condition
  let c := H.flip.lift a (b ≫ k) hs
  have hc₁ : c ≫ v = a := H.flip.lift_fst a (b ≫ k) hs
  have hc₂ : c ≫ g = b ≫ k := H.flip.lift_snd a (b ≫ k) hs
  have hc : IsPullback b c k g := by
    apply (IsPullback.paste_vert_iff H hc₂.symm).mp
    rw [hc₁, hk]
    exact (IsPullback.of_hasPullback f i).flip
  let : IsFinite b := MorphismProperty.of_isPullback (P := @IsFinite) hc.flip inferInstance
  let : Flat b := MorphismProperty.of_isPullback (P := @Flat) hc.flip inferInstance
  have hSquare : a ≫ f = b ≫ i := pullback.condition
  let hFinite : IsFinite (a ≫ f ≫ p) := by
    rw [← Category.assoc, hSquare, Category.assoc]
    infer_instance
  let : IsFinite (a ≫ f ≫ p) := hFinite
  have hRank (z : Z) : b.finrank z = r :=
    (Scheme.Hom.finrank_of_isPullback c b g k hc.flip z).trans (hr (k z))
  exact ⟨hFinite, actualFiniteClosedSubschemeCycle_pullback_pushforward_on_cut i p f r hRank⟩

end Projection

section MovingFamily

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
variable {X : Scheme.{u}} (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Proj 𝒜)

/-- A moving flag with its actual terminal immersion, its original
homogeneous equations, and the finite inverse image of that same cut. -/
structure ActualCoveredCartierCut (n d : ℕ) where
  terminal : Scheme.{u}
  inclusion : terminal ⟶ Proj 𝒜
  equations : List (𝒜 d)
  flag : ActualSchemeCartierFlag n inclusion
  equationCount : equations.length = n
  commonZeros : Set.range inclusion =
    {x : Proj 𝒜 | ∀ a ∈ equations, x ∉ Proj.basicOpen 𝒜 (a : A)}
  finite : IsFinite (inclusion ≫ p)
  preimageFinite : IsFinite (pullback.fst f inclusion ≫ f ≫ p)

variable {𝒜 p f} {n d : ℕ}

/-- The target zero-cycle of the actual terminal scheme. -/
def ActualCoveredCartierCut.targetCycle (C : ActualCoveredCartierCut 𝒜 p f n d) :
    AlgebraicCycle (Proj 𝒜) ℤ := by
  let : IsClosedImmersion C.inclusion := C.flag.isClosedImmersion
  let : IsFinite (C.inclusion ≫ p) := C.finite
  exact actualFiniteClosedSubschemeCycle C.inclusion p

/-- The source zero-cycle of the literal inverse image of the terminal scheme. -/
def ActualCoveredCartierCut.sourceCycle (C : ActualCoveredCartierCut 𝒜 p f n d) :
    AlgebraicCycle X ℤ := by
  let : IsClosedImmersion C.inclusion := C.flag.isClosedImmersion
  let : IsClosedImmersion (pullback.fst f C.inclusion) :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f C.inclusion inferInstance
  let : IsFinite (pullback.fst f C.inclusion ≫ f ≫ p) := C.preimageFinite
  exact actualFiniteClosedSubschemeCycle (pullback.fst f C.inclusion) (f ≫ p)

/-- The target coefficient at a terminal point is its intrinsic Artin length. -/
theorem ActualCoveredCartierCut.targetCycle_apply_terminal
    (C : ActualCoveredCartierCut 𝒜 p f n d) (z : C.terminal) :
    C.targetCycle (C.inclusion z) =
      ((Module.length (C.terminal.presheaf.stalk z)
        (C.terminal.presheaf.stalk z)).toNat : ℤ) := by
  let : IsClosedImmersion C.inclusion := C.flag.isClosedImmersion
  let : IsFinite (C.inclusion ≫ p) := C.finite
  change actualFiniteClosedSubschemeCycle C.inclusion p (C.inclusion z) = _
  rw [actualFiniteClosedSubschemeCycle_apply, actualFiniteSchemeFundamentalCycle_apply]

/-- The source coefficient is the actual stalk length of the same
scheme-theoretic pullback. The latter has the comap of the original kernel. -/
theorem ActualCoveredCartierCut.sourceCycle_apply_terminal
    (C : ActualCoveredCartierCut 𝒜 p f n d)
    (z : (pullback f C.inclusion : Scheme.{u})) :
    let a := pullback.fst f C.inclusion
    a.ker = C.inclusion.ker.comap f ∧ C.sourceCycle (a z) =
      ((Module.length ((pullback f C.inclusion : Scheme.{u}).presheaf.stalk z)
        ((pullback f C.inclusion : Scheme.{u}).presheaf.stalk z)).toNat : ℤ) := by
  let : IsClosedImmersion C.inclusion := C.flag.isClosedImmersion
  let a := pullback.fst f C.inclusion
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f C.inclusion inferInstance
  let : IsFinite (a ≫ f ≫ p) := C.preimageFinite
  refine ⟨Scheme.IdealSheafData.ker_fst_of_isClosedImmersion C.inclusion f, ?_⟩
  change actualFiniteClosedSubschemeCycle a (f ≫ p) (a z) = _
  rw [actualFiniteClosedSubschemeCycle_apply, actualFiniteSchemeFundamentalCycle_apply]

/-- Finitely many prescribed degrees admit actual moving cuts in the same
generic finite flat open, with one positive rank for all pushforwards and
all integer-weighted cycle degrees. The cuts do not depend on the weights. -/
theorem exists_actualMovingCartierCuts_common_degree
    [Infinite K] [Nontrivial A] [IsNoetherianRing A]
    [NoetherianSpace (Proj 𝒜)] [IsIntegral (Proj 𝒜)] [IsLocallyNoetherian (Proj 𝒜)]
    [IsProper p] [IsProper f] {ι : Type v} [Fintype ι] (d : ι → ℕ) (n : ℕ)
    (hd : ∀ k, 0 < d k) (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ k (x : Proj 𝒜), ∃ a : 𝒜 (d k), x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) = n)
    (h : (f ⁻¹' {genericPoint (Proj 𝒜)}).Finite)
    (hn : (f ⁻¹' {genericPoint (Proj 𝒜)}).Nonempty) :
    ∃ (U P : Scheme.{u}) (j : U ⟶ Proj 𝒜) (v : P ⟶ X) (g : P ⟶ U) (r : ℕ),
      IsAffine U ∧ IsOpenImmersion j ∧ genericPoint (Proj 𝒜) ∈ Set.range j ∧
      IsPullback g v j f ∧ IsFinite g ∧ Flat g ∧ 0 < r ∧ (∀ x : U, g.finrank x = r) ∧
      ∃ cut : ∀ k, ActualCoveredCartierCut 𝒜 p f n (d k),
        (∀ k, Set.range (cut k).inclusion ⊆ Set.range j ∧
          0 < actualProperCycleDegree p (cut k).targetCycle ∧
          0 < actualProperCycleDegree (f ≫ p) (cut k).sourceCycle ∧
          actualProperCyclePushforward f (cut k).sourceCycle =
            (r : ℤ) • (cut k).targetCycle) ∧
        ∀ w : ι → ℤ,
          actualProperCyclePushforward f (∑ k, w k • (cut k).sourceCycle) =
            (r : ℤ) • (∑ k, w k • (cut k).targetCycle) ∧
          actualProperCycleDegree (f ≫ p) (∑ k, w k • (cut k).sourceCycle) =
            (r : ℤ) * actualProperCycleDegree p (∑ k, w k • (cut k).targetCycle) := by
  obtain ⟨U, P, j, v, g, r, hU, hOpen, hGeneric, H, hFinite, hFlat, hr, hRank⟩ :=
    exists_actualProperGenericFiniteFlatOpen f h hn
  let : IsOpenImmersion j := hOpen
  let : IsFinite g := hFinite
  let : Flat g := hFlat
  let C := (j.opensRange : Set (Proj 𝒜))ᶜ
  have hC : IsClosed C := j.opensRange.isOpen.isClosed_compl
  have hBad : topologicalKrullDim C < n := by
    refine actualClosedSubspace_dimension_lt_of_noComponent hC hDim.le ?_
    intro D hD hIncl
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hD
    have hInside : genericPoint (Proj 𝒜) ∈ (j.opensRange : Set (Proj 𝒜)) := by
      rwa [Scheme.Hom.coe_opensRange]
    exact hIncl (hD.symm ▸ Set.mem_univ (genericPoint (Proj 𝒜))) hInside
  have hCuts (k : ι) : ∃ B : ActualCoveredCartierCut 𝒜 p f n (d k),
      Set.range B.inclusion ⊆ Set.range j ∧ 0 < actualProperCycleDegree p B.targetCycle ∧
      0 < actualProperCycleDegree (f ≫ p) B.sourceCycle ∧
      actualProperCyclePushforward f B.sourceCycle = (r : ℤ) • B.targetCycle := by
    obtain ⟨Z, i, L, hFlag, hLen, hZero, hAvoid, _, hFin, hPos⟩ :=
      exists_actualProj_moving_saturatedCartierFlag_positive_cycle 𝒜 p (hd k) hConst
        (hBase k) hC hDim hBad
    let : IsClosedImmersion i := hFlag.isClosedImmersion
    let : IsFinite (i ≫ p) := hFin
    have hi : Set.range i ⊆ Set.range j := by
      intro x hx
      by_contra hxj
      have hxC : x ∈ C := by
        change x ∉ (j.opensRange : Set (Proj 𝒜))
        rwa [Scheme.Hom.coe_opensRange]
      exact Set.disjoint_left.mp hAvoid hx hxC
    obtain ⟨hFinPull, hPush⟩ := closedCut_cycleProjection_from_open i p f j v g H hi r hRank
    let B : ActualCoveredCartierCut 𝒜 p f n (d k) :=
      ⟨Z, i, L, hFlag, hLen, hZero, hFin, hFinPull⟩
    have hPushB : actualProperCyclePushforward f B.sourceCycle = (r : ℤ) • B.targetCycle :=
      hPush
    have hTargetPos : 0 < actualProperCycleDegree p B.targetCycle := hPos
    have hSourcePos : 0 < actualProperCycleDegree (f ≫ p) B.sourceCycle := by
      rw [← actualProperCycleDegree_pushforward f p, hPushB, map_zsmul, zsmul_eq_mul]
      exact mul_pos (Int.natCast_pos.mpr hr) hTargetPos
    exact ⟨B, hi, hTargetPos, hSourcePos, hPushB⟩
  choose cut hCut using hCuts
  refine ⟨U, P, j, v, g, r, hU, hOpen, hGeneric, H, hFinite, hFlat, hr, hRank, cut, hCut, ?_⟩
  intro w
  have push : actualProperCyclePushforward f (∑ k, w k • (cut k).sourceCycle) =
      (r : ℤ) • (∑ k, w k • (cut k).targetCycle) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hCut k).2.2.2, smul_comm (w k) (r : ℤ)]
  refine ⟨push, ?_⟩
  rw [← actualProperCycleDegree_pushforward f p, push, map_zsmul]
  exact zsmul_eq_mul _ _

end MovingFamily

end WP.AlgebraicGeometry
