import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceComparisonEtale

/-! Constructing étale slices of versal families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}


/-- Only existence of infinitesimal lifts for the comparison is required.
This condition allows an arbitrary number of redundant parameters. -/
def Versal (p : S ⟶ K) (F : StableMarkedCurveFamily S g n) : Prop :=
  ∀ {B : Scheme.{0}} (b : B ⟶ K) [LocallyOfFiniteType b] (D : StableMarkedCurveFamily B g n)
    {P : Over (pullback b p)},
    (actualStableChartComparison b p D F).obj.RepresentableBy P →
      Condition (P.hom ≫ pullback.fst b p) b

/-- All locally finite type comparison tests are étale. -/
def Normalized (p : S ⟶ K) (F : StableMarkedCurveFamily S g n) : Prop :=
  ∀ {B : Scheme.{0}} (b : B ⟶ K) [LocallyOfFiniteType b] (D : StableMarkedCurveFamily B g n)
    {P : Scheme.{0}} (L : MarkedChartSpan b p D F P), L.Universal → Etale L.left

theorem Versal.restrict (h : Versal p F) (hr : 2 < 2 * g + n)
    (j : R ⟶ S) [IsOpenImmersion j] : Versal (j ≫ p) (cartesianStableFamily F j) := by
  intro B b _ D P e
  obtain ⟨Y, ⟨d⟩, _⟩ := exists_actualStableChartPullback b p D F hr
  let L := MarkedChartSpan.represented d
  let M := MarkedChartSpan.represented e
  obtain ⟨i, hi⟩ := restricted_iso L j (MarkedChartSpan.represented_universal d) M
    (MarkedChartSpan.represented_universal e)
  change Condition M.left b
  rw [← hi]
  have hL : Condition L.left b := h b D d
  have hU : Condition (pullback.fst L.right j ≫ L.left) b := hL.source _
  intro A _ _ _ σ
  exact hU.source i.hom σ

theorem Versal.normalized (h : Versal p F) [LocallyOfFiniteType p] (hr : 2 < 2 * g + n)
    (P : MarkedChartSpan p p F F U) (hp : P.Universal) {e : S ⟶ U}
    (he : (identitySpan p F).Factors P e) (k : V ⟶ S) [LocallyOfFiniteType k] [Mono k]
    (ha : Adjustment P.left P.right e k) :
    Normalized (k ≫ p) (cartesianStableFamily F k) := by
  intro B b _ D X L hl
  obtain ⟨Y, ⟨d⟩, _, ht, _⟩ := exists_actualStableChartPullback b p D F hr
  let C := MarkedChartSpan.represented d
  let : LocallyOfFiniteType C.left := inferInstanceAs (LocallyOfFiniteType
    (Y.hom ≫ pullback.fst b p))
  exact restricted_etale C P k (MarkedChartSpan.represented_universal d) hp he ha (h b D d) L hl

theorem Versal.slice_affine {A : CommRingCat.{0}} {v : Spec A ⟶ K} [LocallyOfFiniteType v]
    {E : StableMarkedCurveFamily (Spec A) g n} (h : Versal v E) (hr : 2 < 2 * g + n)
    (w : K ⟶ Spec A) (hw : w ≫ v = 𝟙 _) :
    ∃ (Z : Scheme.{0}) (k : Z ⟶ Spec A), LocallyOfFiniteType k ∧ Mono k ∧
      (∃ t, t ≫ k = w) ∧ Normalized (k ≫ v) (cartesianStableFamily E k) := by
  obtain ⟨Y, ⟨d⟩, haf, ht, hu, _⟩ := exists_actualStableChartPullback v v E E hr
  let P := MarkedChartSpan.represented d
  have hp : P.Universal := MarkedChartSpan.represented_universal d
  obtain ⟨e, he, _⟩ := hp (identitySpan v E)
  let : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  obtain ⟨Z, k, hk, hm, hw', ha⟩ := adjustment_exists v Y.hom e he.1 he.2.1 (h v E d) w hw
  exact ⟨Z, k, hk, hm, hw', h.normalized hr P hp he k ha⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
