import Papers.WP.Proof.AlgebraicGeometry.ActualProperOrbitChartCutDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlagFiniteFlatDegree

/-! A positive moving cut for a proper map with a free affine quotient chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.AlgebraicGeometry

namespace WP.NefFoundations

/-- Work over the good chart only. The equations move the terminal scheme
away from the whole exceptional set. Both proper degrees are positive and
the pushforward multiplicity is the group order of the given action. -/
theorem exists_actualMovingProjectiveOrbitCut
    {K A R B G : Type} [Field K] [Infinite K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [TopologicalSpace.NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {d n : ℕ} (hd : 0 < d)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) = n)
    [CommRing R] [CommRing B] [Group G] [Fintype G]
    [Algebra K B] [Algebra.FiniteType K B]
    [Algebra R B] [MulSemiringAction G B] [SMulCommClass G R B]
    [SMulCommClass G K B] [Algebra.IsInvariant R B G]
    {X : Scheme.{0}} (f : X ⟶ Proj 𝒜) [IsProper f]
    (u : Spec (CommRingCat.of B) ⟶ X)
    (v : Spec (CommRingCat.of R) ⟶ Proj 𝒜) [IsOpenImmersion v]
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap R B))) f v)
    (hinj : Function.Injective (algebraMap R B))
    (hfree : ∀ (ev : B →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b)
    (hBad : topologicalKrullDim ↥((Set.range v)ᶜ : Set (Proj 𝒜)) < n) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ Proj 𝒜) (L : List (𝒜 d))
        (hFlag : ActualSchemeCartierFlag n i),
      L.length = n ∧ Set.range i = {x : Proj 𝒜 | ∀ a ∈ L, x ∉ Proj.basicOpen 𝒜 (a : A)} ∧
      Set.range i ⊆ Set.range v ∧ Nonempty Y ∧ Nonempty (pullback f i : Scheme.{0}) ∧
      ∃ (hFinite : IsFinite (i ≫ p)) (hImage : IsFinite (pullback.fst f i ≫ f ≫ p)),
        letI : IsClosedImmersion i := hFlag.isClosedImmersion
        let a := pullback.fst f i
        letI : IsClosedImmersion a :=
          MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
        letI : IsFinite (i ≫ p) := hFinite
        letI : IsFinite (a ≫ f ≫ p) := hImage
        let c := actualFiniteClosedSubschemeCycle i p
        let b := actualFiniteClosedSubschemeCycle a (f ≫ p)
        a.ker = i.ker.comap f ∧ 0 < actualProperCycleDegree p c ∧
        actualProperCyclePushforward f b = (Fintype.card G : ℤ) • c ∧
        actualProperCycleDegree (f ≫ p) b =
          (Fintype.card G : ℤ) * actualProperCycleDegree p c ∧
        0 < actualProperCycleDegree (f ≫ p) b := by
  obtain ⟨Y, i, L, hf, hLen, hEq, hAvoid, hY, hFin, hPos⟩ :=
    exists_actualProj_moving_saturatedCartierFlag_positive_cycle 𝒜 p hd hConst hBase
      (IsOpenImmersion.isOpen_range v).isClosed_compl hDim hBad
  have hs : Set.range i ⊆ Set.range v := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hAvoid hx hn
  let : IsClosedImmersion i := hf.isClosedImmersion
  let : IsFinite (i ≫ p) := hFin
  let a := pullback.fst f i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
  obtain ⟨hImage, hPush, hDegree⟩ := actualProperOrbitChartCut_degree f u v sq hinj hfree
    p i (IsOpenImmersion.lift v i hs) (IsOpenImmersion.lift_fac v i hs)
  let : IsFinite (a ≫ f ≫ p) := hImage
  have hPos' : 0 < actualProperCycleDegree (f ≫ p)
      (actualFiniteClosedSubschemeCycle a (f ≫ p)) := by
    rw [hDegree]
    exact mul_pos (Int.natCast_pos.mpr (Fintype.card_pos (α := G))) hPos
  exact ⟨Y, i, L, hf, hLen, hEq, hs, hY,
    actualFiniteClosedSubscheme_nonempty_of_degree_pos a (f ≫ p) hPos',
    hFin, hImage, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f,
    hPos, hPush, hDegree, hPos'⟩

end WP.NefFoundations
