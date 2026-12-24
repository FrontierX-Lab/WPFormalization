import Papers.WP.Proof.AlgebraicGeometry.ActualFreePointOrbitChart
import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlagCommonDegree

/-! A single free point of the quotient controls all the moving cycles.
The chosen equations work simultaneously for all signed sums of these cycles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.NefFoundations

private theorem orbit_chart_pushforward
    {K : Type} [Field K] {U P X Y Z : Scheme.{0}}
    (f : X ⟶ Y) [IsProper f] (j : U ⟶ Y) (w : P ⟶ X) (q : P ⟶ U)
    [IsFinite q] [Flat q] (sq : IsPullback w q f j)
    (m : ℕ) (hr : ∀ x, q.finrank x = m)
    (i : Z ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)]
    (k : Z ⟶ U) (hk : k ≫ j = i) :
    ∃ h : IsFinite (pullback.fst f i ≫ f ≫ p),
      letI : IsFinite (pullback.fst f i ≫ f ≫ p) := h
      letI : IsClosedImmersion (pullback.fst f i) :=
        MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
      actualProperCyclePushforward f
          (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
        (m : ℤ) • actualFiniteClosedSubschemeCycle i p := by
  subst i
  have hc := (IsPullback.of_hasPullback f (k ≫ j)).of_right' sq
  let : IsFinite (pullback.snd f (k ≫ j)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hc inferInstance
  let : Flat (pullback.snd f (k ≫ j)) :=
    MorphismProperty.of_isPullback (P := @Flat) hc inferInstance
  let hf : IsFinite (pullback.fst f (k ≫ j) ≫ f ≫ p) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  refine ⟨hf, actualFiniteClosedSubschemeCycle_pullback_pushforward_on_cut (k ≫ j) p f m ?_⟩
  exact fun z => (Scheme.Hom.finrank_of_isPullback _ _ _ _ hc z).trans (hr (k z))

/-- Move all the specified cuts into a common open of the given quotient.
Its group order multiplies each fundamental cycle under proper pushforward,
including the actual local lengths, and all weighted degrees. -/
theorem exists_actualFreePointMovingCartierFamily
    {K A R B G ι : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    [IrreducibleSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    [Fintype ι] (d : ι → ℕ) (n : ℕ) (hd : ∀ k, 0 < d k)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ k (x : Proj 𝒜), ∃ a : 𝒜 (d k), x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) = n)
    [CommRing R] [CommRing B] [Group G] [Fintype G] [Algebra K B] [Algebra R B]
    [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G K B]
    [Algebra.IsInvariant R B G]
    {X : Scheme.{0}} (f : X ⟶ Proj 𝒜) [IsProper f]
    (u : Spec (CommRingCat.of B) ⟶ X)
    (v : Spec (CommRingCat.of R) ⟶ Proj 𝒜) [IsOpenImmersion v]
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap R B))) f v)
    (hinj : Function.Injective (algebraMap R B)) (ev : B →ₐ[K] K)
    (hfree : ∀ g : G, g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b) :
    ∃ cut : ∀ k, ActualCoveredCartierCut 𝒜 p f n (d k),
      (∀ k, Set.range (cut k).inclusion ⊆ Set.range v ∧
        0 < actualProperCycleDegree p (cut k).targetCycle ∧
        0 < actualProperCycleDegree (f ≫ p) (cut k).sourceCycle ∧
        actualProperCyclePushforward f (cut k).sourceCycle =
          (Fintype.card G : ℤ) • (cut k).targetCycle) ∧
      ∀ a : ι → ℤ,
        actualProperCyclePushforward f (∑ k, a k • (cut k).sourceCycle) =
          (Fintype.card G : ℤ) • (∑ k, a k • (cut k).targetCycle) ∧
        actualProperCycleDegree (f ≫ p) (∑ k, a k • (cut k).sourceCycle) =
          (Fintype.card G : ℤ) * actualProperCycleDegree p (∑ k, a k • (cut k).targetCycle) := by
  obtain ⟨U, P, j, w, q, hU, hOpen, hj, hsq, hFin, hEt, _, hr⟩ :=
    exists_actualFreePointOrbitChart f u v sq hinj ev hfree
  let : IsOpenImmersion j := hOpen
  let : IsFinite q := hFin
  let : Etale q := hEt
  have hC := (IsOpenImmersion.isOpen_range j).isClosed_compl
  have hBad : topologicalKrullDim ↥((Set.range j)ᶜ : Set (Proj 𝒜)) < n := by
    refine actualClosedSubspace_dimension_lt_of_noComponent hC hDim.le ?_
    intro D hD hIncl
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hD
    subst D
    obtain ⟨z⟩ := hU
    exact hIncl (Set.mem_univ (j z)) ⟨z, rfl⟩
  have cuts (k : ι) : ∃ C : ActualCoveredCartierCut 𝒜 p f n (d k),
      Set.range C.inclusion ⊆ Set.range v ∧ 0 < actualProperCycleDegree p C.targetCycle ∧
      0 < actualProperCycleDegree (f ≫ p) C.sourceCycle ∧
      actualProperCyclePushforward f C.sourceCycle = (Fintype.card G : ℤ) • C.targetCycle := by
    obtain ⟨Z, i, L, hf, hLen, hEq, hAvoid, _, hFinite, hPos⟩ :=
      exists_actualProj_moving_saturatedCartierFlag_positive_cycle 𝒜 p (hd k) hConst
        (hBase k) hC hDim hBad
    let : IsClosedImmersion i := hf.isClosedImmersion
    let : IsFinite (i ≫ p) := hFinite
    have hi : Set.range i ⊆ Set.range j := by
      intro x hx
      by_contra hn
      exact Set.disjoint_left.mp hAvoid hx hn
    obtain ⟨hImage, hPush⟩ := orbit_chart_pushforward f j w q hsq _ hr i p
      (IsOpenImmersion.lift j i hi) (IsOpenImmersion.lift_fac j i hi)
    let C : ActualCoveredCartierCut 𝒜 p f n (d k) :=
      ⟨Z, i, L, hf, hLen, hEq, hFinite, hImage⟩
    have h : actualProperCyclePushforward f C.sourceCycle =
        (Fintype.card G : ℤ) • C.targetCycle := hPush
    refine ⟨C, hi.trans hj, hPos, ?_, h⟩
    rw [← actualProperCycleDegree_pushforward f p, h, map_zsmul, zsmul_eq_mul]
    exact mul_pos (Int.natCast_pos.mpr (Fintype.card_pos (α := G))) hPos
  choose cut hc using cuts
  refine ⟨cut, hc, fun a => ?_⟩
  have push : actualProperCyclePushforward f (∑ k, a k • (cut k).sourceCycle) =
      (Fintype.card G : ℤ) • (∑ k, a k • (cut k).targetCycle) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hc k).2.2.2, smul_comm (a k) (Fintype.card G : ℤ)]
  refine ⟨push, ?_⟩
  rw [← actualProperCycleDegree_pushforward f p, push, map_zsmul]
  exact zsmul_eq_mul _ _

end WP.NefFoundations
