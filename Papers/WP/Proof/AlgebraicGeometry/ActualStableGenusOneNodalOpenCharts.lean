import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartIrreducibleImage

/-! The genus-one charts are étale on arbitrary tests of the whole stable stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace NodalFreshMark

variable {m : ℕ} (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
    (A : ∀ i, StableMarkedCurveFamily (B i) 1 m)

open WeierstrassProjective

local notation "axis" => actualOnePointNormalizedChartGround

private theorem presentation_succ (hm : 1 ≤ m) (h : JointIrreducibleAtlas B b A) :
    JointIrreducibleAtlas (fun i => parameter (A i)) (fun i => base (A i) ≫ b i)
      (fun i => family (A i)) := by
  refine ⟨fun i => family_irreducible (A i) (h.1 i), ?_⟩
  intro R r D hD
  let P := dropLastPositive r D (by decide) hm hD
  obtain ⟨Y, C, hc, he, hs⟩ := h.2 r P hD
  exact ⟨Y, fun i => MarkedChartSpan.Nodal.withExtra D (A i) P.stable (C i),
    fun i => MarkedChartSpan.Nodal.universal_withExtra D (A i) P.stable (C i) (hc i), he, hs⟩

/-- Both iterated configuration schemes are locally of finite presentation
over the ground field. -/
theorem exists_presentedAtlas (hn : 1 ≤ n) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 n),
      JointIrreducibleAtlas U s H ∧ ∀ i, LocallyOfFinitePresentation (s i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : LocallyOfFinitePresentation axis :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr
          (Algebra.FinitePresentation.polynomial ℂ ℂ))
    exact ⟨_, _, _, jointIrreducibleAtlas_one, fun _ => hp⟩
  | succ m hm ih =>
    obtain ⟨U, s, H, hH, hs⟩ := ih
    refine ⟨_, _, _, presentation_succ U s H hm hH, ?_⟩
    intro i
    have := hs i
    have := (H i).prestable.lfp
    have : IsOpenImmersion (point (H i)) := inferInstance
    change LocallyOfFinitePresentation ((point (H i) ≫ (H i).prestable.projection) ≫ s i)
    infer_instance

end NodalFreshMark

/-- The two genuine families of stable genus-one curves with any positive number
of marks define representable étale charts on the whole stable stack. Every base
change to their joint image is exactly a family with geometrically irreducible fibres. -/
theorem exists_actualStableGenusOneNodalOpenCharts (n : ℕ) (hn : 1 ≤ n) :
    ∃ (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
      (A : ∀ i, StableMarkedCurveFamily (B i) 1 n),
      (∀ i, LocallyOfFinitePresentation (b i)) ∧
      (∀ i, ActualMarkedIrreducibleFibres (A i)) ∧
      ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 n),
        ∃ Y : ∀ i, Over (pullback r (b i)),
          (∀ i, Nonempty ((actualStableChartComparison r (b i) D (A i)).obj.RepresentableBy
            (Y i))) ∧
          (∀ i, Etale ((Y i).hom ≫ pullback.fst r (b i))) ∧
          ∀ {X : Scheme.{0}} (s : X ⟶ R),
            ActualMarkedIrreducibleFibres (cartesianStableFamily D s) ↔
            Set.range s ⊆ ⋃ i, Set.range ((Y i).hom ≫ pullback.fst r (b i)) := by
  obtain ⟨B, b, A, h, hp⟩ := NodalFreshMark.exists_presentedAtlas hn
  refine ⟨B, b, A, hp, h.1, ?_⟩
  intro R r D
  choose Y hy using fun i => exists_actualStableChartPullback_finitePresentation r (b i)
    D (A i) (by omega)
  let e (i : Bool) := (hy i).1.some
  let C (i : Bool) := MarkedChartSpan.represented (e i)
  have hc (i : Bool) : (C i).Universal := MarkedChartSpan.represented_universal (e i)
  have he (i : Bool) : Etale (C i).left := by
    have : LocallyOfFinitePresentation (C i).left := (hy i).2
    apply (C i).etale_of_irreducible_tests (hc i) (h.1 i)
    intro X s hX
    obtain ⟨U, E, hu, ht, _⟩ := h.2 (s ≫ r) (cartesianStableFamily D s) hX
    exact ⟨U i, E i, hu i, ht i⟩
  exact ⟨Y, fun i => ⟨e i⟩, he, fun s => NodalFreshMark.irreducible_iff
    B b A h r D (fun i => (Y i).left) C hc he s⟩

/-- Geometric irreducibility is represented by a canonical open locus in every
actual genus-one stable marked family, including families with reducible fibres. -/
theorem actualStableGenusOne_irreducible_open (hn : 1 ≤ n) (r : T ⟶ ground)
    (D : StableMarkedCurveFamily T 1 n) :
    ∃ U : T.Opens, ∀ {X : Scheme.{0}} (s : X ⟶ T),
      ActualMarkedIrreducibleFibres (cartesianStableFamily D s) ↔ Set.range s ⊆ U := by
  obtain ⟨B, b, A, _, _, h⟩ := exists_actualStableGenusOneNodalOpenCharts n hn
  obtain ⟨Y, _, he, hs⟩ := h r D
  refine ⟨⟨⋃ i, Set.range ((Y i).hom ≫ pullback.fst r (b i)), isOpen_iUnion ?_⟩, hs⟩
  intro i
  have := he i
  exact ((Y i).hom ≫ pullback.fst r (b i)).isOpenMap.isOpen_range

end WP.AlgebraicGeometry.MarkedCurves
