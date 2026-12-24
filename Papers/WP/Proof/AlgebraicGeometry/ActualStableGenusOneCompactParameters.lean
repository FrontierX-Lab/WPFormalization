import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartLiteralRestriction

/-! Quasi-compactness of the two actual genus-one parameter schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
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

private theorem parameter_compact (i : Bool) [CompactSpace (B i)]
    [LocallyOfFinitePresentation (b i)] : CompactSpace (parameter (A i)) := by
  let : IsLocallyNoetherian (B i) := LocallyOfFiniteType.isLocallyNoetherian (b i)
  let : IsProper (A i).prestable.projection := (A i).prestable.proper
  let : CompactSpace (A i).prestable.curve :=
    QuasiCompact.compactSpace_of_compactSpace (A i).prestable.projection
  let : IsLocallyNoetherian (A i).prestable.curve :=
    LocallyOfFiniteType.isLocallyNoetherian (A i).prestable.projection
  let : AlgebraicGeometry.IsNoetherian (A i).prestable.curve := ⟨⟩
  let V : Set (A i).prestable.curve := (parameterOpen (A i)).carrier
  have hc : IsCompact V := NoetherianSpace.isCompact V
  exact isCompact_iff_compactSpace.mp hc

private theorem compact_succ (hm : 1 ≤ m) (h : JointIrreducibleAtlas B b A) :
    JointIrreducibleAtlas (fun i => parameter (A i)) (fun i => base (A i) ≫ b i)
      (fun i => family (A i)) := by
  refine ⟨fun i => family_irreducible (A i) (h.1 i), ?_⟩
  intro R r D hD
  let P := dropLastPositive r D (by decide) hm hD
  obtain ⟨Y, C, hc, he, hs⟩ := h.2 r P hD
  exact ⟨Y, fun i => MarkedChartSpan.Nodal.withExtra D (A i) P.stable (C i),
    fun i => MarkedChartSpan.Nodal.universal_withExtra D (A i) P.stable (C i) (hc i), he, hs⟩

/-! Both parameter schemes are quasi-compact and locally of finite presentation. -/
theorem exists_compactAtlas (hn : 1 ≤ n) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 n),
      JointIrreducibleAtlas U s H ∧
      ∀ i, LocallyOfFinitePresentation (s i) ∧ CompactSpace (U i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : LocallyOfFinitePresentation axis :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr
          (Algebra.FinitePresentation.polynomial ℂ ℂ))
    exact ⟨_, _, _, jointIrreducibleAtlas_one, fun _ => ⟨hp, inferInstance⟩⟩
  | succ m hm ih =>
    obtain ⟨U, s, H, hH, hs⟩ := ih
    refine ⟨_, _, _, compact_succ U s H hm hH, ?_⟩
    intro i
    have := (hs i).1
    have := (hs i).2
    refine ⟨?_, parameter_compact U s H i⟩
    have := (H i).prestable.lfp
    have : IsOpenImmersion (point (H i)) := inferInstance
    change LocallyOfFinitePresentation ((point (H i) ≫ (H i).prestable.projection) ≫ s i)
    infer_instance

end NodalFreshMark

end WP.AlgebraicGeometry.MarkedCurves
