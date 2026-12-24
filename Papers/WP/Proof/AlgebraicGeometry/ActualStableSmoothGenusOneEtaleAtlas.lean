import Papers.WP.Proof.AlgebraicGeometry.ActualStableUniversalExtraMarkAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointEtaleAtlas

/-! Restriction of the two Weierstrass charts and all smooth genus-one configurations. -/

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

namespace FreshMark

/-- The smooth open of the original family, including its actual structure map. -/
abbrev smoothOpen : S.Opens := by
  let : IsProper F.prestable.projection := F.prestable.proper
  exact actualSmoothFamilyOpen F.prestable.projection 1

theorem smoothOpen_iff (s : T ⟶ S) :
    Set.range s ⊆ Set.range (smoothOpen F).ι ↔
      SmoothOfRelativeDimension 1 (pullback.snd F.prestable.projection s) := by
  let : IsProper F.prestable.projection := F.prestable.proper
  let : Flat F.prestable.projection := F.prestable.flat
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  exact actualSmoothFamilyOpen_iff _ _ _

theorem smoothOpen_smooth :
    SmoothOfRelativeDimension 1 (cartesianStableFamily F (smoothOpen F).ι).prestable.projection :=
  (smoothOpen_iff F _).mp Set.Subset.rfl

variable {q p G F}

/-- When the left family is smooth, comparison with the right family factors through
its smooth open and the same representing scheme remains universal. -/
theorem universal_over_smoothOpen [SmoothOfRelativeDimension 1 G.prestable.projection]
    (C : MarkedChartSpan q p G F W) (hc : C.Universal) :
    ∃ D : MarkedChartSpan q ((smoothOpen F).ι ≫ p) G
        (cartesianStableFamily F (smoothOpen F).ι) W,
      D.Universal ∧ D.left = C.left ∧ D.right ≫ (smoothOpen F).ι = C.right := by
  let : IsProper F.prestable.projection := F.prestable.proper
  let : Flat F.prestable.projection := F.prestable.flat
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  let k := IsOpenImmersion.lift (smoothOpen F).ι C.right C.smooth_parameter
  have hk : k ≫ (smoothOpen F).ι = C.right := IsOpenImmersion.lift_fac _ _ _
  exact ⟨C.liftRight _ _ hk, C.universal_liftRight _ _ hk hc, rfl, hk⟩

open WeierstrassProjective

local notation "axis" => actualOnePointNormalizedChartGround
local notation "cubic" => actualOnePointFixedNormalizedEtaleChart

/-- Restrict the two actual one-pointed families to their smooth opens. They retain
the original jointly surjective étale comparisons against smooth test families. -/
theorem jointSmoothAtlas_one :
    JointSmoothAtlas (fun i => (smoothOpen (cubic i)).toScheme)
      (fun i => (smoothOpen (cubic i)).ι ≫ axis)
      (fun i => cartesianStableFamily (cubic i) (smoothOpen (cubic i)).ι) := by
  refine ⟨fun i => smoothOpen_smooth _, ?_⟩
  intro R r D hD
  obtain ⟨Y, he, ht, hs, _⟩ := exists_actualStableOnePointEtaleAtlasPullback r D
  let C (i : Bool) := MarkedChartSpan.represented (he i).some
  choose B hb using fun i =>
    universal_over_smoothOpen (C i) (MarkedChartSpan.represented_universal (he i).some)
  refine ⟨fun i => (Y i).left, B, fun i => (hb i).1, ?_, ?_⟩
  · intro i
    rw [(hb i).2.1]
    exact ht i
  intro x
  obtain ⟨i, y, hy⟩ := hs x
  exact ⟨i, y, (congrArg (fun f : (Y i).left ⟶ R => f y) (hb i).2.1).trans hy⟩

/-- Two explicit iterated configuration schemes suffice for every positive number
of ordered marks on a smooth curve of genus one. -/
theorem exists_jointSmoothAtlas_genusOne (hn : 1 ≤ n) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 n), JointSmoothAtlas U s H := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, _, _, jointSmoothAtlas_one⟩
  | succ m hm ih =>
    obtain ⟨B, b, A, hA⟩ := ih
    exact jointSmoothAtlas_succ B b A hm hA

end FreshMark

/-- Two genuine smooth families give a representable surjective étale chart
on the smooth genus-one substack for every stable number of ordered marks. -/
theorem exists_actualStableSmoothGenusOneEtaleAtlas (n : ℕ) (hn : 1 ≤ n) :
    ∃ (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
      (A : ∀ i, StableMarkedCurveFamily (B i) 1 n),
      (∀ i, SmoothOfRelativeDimension 1 (A i).prestable.projection) ∧
      ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 n),
        SmoothOfRelativeDimension 1 D.prestable.projection →
        ∃ Y : ∀ i, Over (pullback r (b i)),
          (∀ i, Nonempty ((actualStableChartComparison r (b i) D (A i)).obj.RepresentableBy
            (Y i))) ∧
          (∀ i, Etale ((Y i).hom ≫ pullback.fst r (b i))) ∧
          ∀ x : R, ∃ (i : Bool) (z : (Y i).left), ((Y i).hom ≫ pullback.fst r (b i)) z = x := by
  obtain ⟨B, b, A, h⟩ := FreshMark.exists_jointSmoothAtlas_genusOne hn
  refine ⟨B, b, A, h.1, ?_⟩
  intro R r D hD
  obtain ⟨X, C, hc, he, hs⟩ := h.2 r D hD
  choose Y hy using fun i => exists_actualStableChartPullback r (b i) D (A i) (by omega)
  let E (i : Bool) := (hy i).1.some
  let P (i : Bool) := MarkedChartSpan.represented (E i)
  choose k hk using fun i => (P i).exists_iso (C i)
    (MarkedChartSpan.represented_universal (E i)) (hc i)
  have ht (i : Bool) : (k i).hom ≫ (C i).left = (Y i).hom ≫ pullback.fst r (b i) :=
    (hk i).1
  refine ⟨Y, fun i => ⟨E i⟩, ?_, ?_⟩
  · intro i
    rw [← ht]
    have := he i
    infer_instance
  intro x
  obtain ⟨i, y, hy⟩ := hs x
  refine ⟨i, (k i).inv y, ?_⟩
  rw [← ht, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
  exact hy

end WP.AlgebraicGeometry.MarkedCurves
