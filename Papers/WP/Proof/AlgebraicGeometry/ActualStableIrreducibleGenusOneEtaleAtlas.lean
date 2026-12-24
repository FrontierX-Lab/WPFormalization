import Papers.WP.Proof.AlgebraicGeometry.ActualNodalUniversalExtraMark

/-! Two charts covering all irreducible genus-one curves, including the nodal stratum. -/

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

/-- A pair of charts with universal Cartesian comparisons on every irreducible
test family. The representing bases have jointly surjective étale maps to the test. -/
def JointIrreducibleAtlas : Prop :=
  (∀ i, ActualMarkedIrreducibleFibres (A i)) ∧
  ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 m),
    ActualMarkedIrreducibleFibres D →
      ∃ (Y : Bool → Scheme.{0}) (C : ∀ i, MarkedChartSpan r (b i) D (A i) (Y i)),
        (∀ i, (C i).Universal) ∧ (∀ i, Etale (C i).left) ∧
          ∀ x : R, ∃ (i : Bool) (z : Y i), (C i).left z = x

/-- On an irreducible positive-genus family the last point can be forgotten as long
as one mark remains. -/
def dropLastPositive (q : T ⟶ ground) (G : StableMarkedCurveFamily T g (n + 1))
    (hg : 0 < g) (hn : 1 ≤ n) (hG : ActualMarkedIrreducibleFibres G) :
    StableMarkedCurveFamily T g n := by
  refine actualStableSelectedMarks Fin.castSuccEmb G ?_
  let i := Fin.castLEEmb hn
  let j := i.trans Fin.castSuccEmb
  have hs := actualSelectedOneStable q j G hg hG
  intro K hK hAlg y
  let h := pullback.snd G.prestable.projection y
  let u := fibreMarks (actualPrestableSelectedMarks Fin.castSuccEmb G) y
  let v := fibreMarks (actualPrestableSelectedMarks j G) y
  let f : MarkedFamilyIso h h u u → MarkedFamilyIso h h v v := fun a =>
    ⟨a.iso, a.hom_over, fun k => a.marks (i k)⟩
  let : Finite (MarkedFamilyIso h h v v) := hs K y
  exact Finite.of_injective f (fun _ _ he => MarkedFamilyIso.ext_iso (congrArg
    (fun z : MarkedFamilyIso h h v v => z.iso) he))

/-- On adjoining a point, the two original comparison maps to the given test
scheme are unchanged. In particular étaleness and joint surjectivity persist. -/
theorem jointIrreducibleAtlas_succ (hm : 1 ≤ m) (h : JointIrreducibleAtlas B b A) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 (m + 1)), JointIrreducibleAtlas U s H := by
  refine ⟨fun i => parameter (A i), fun i => base (A i) ≫ b i, fun i => family (A i),
    fun i => family_irreducible (A i) (h.1 i), ?_⟩
  intro R r D hD
  let P := dropLastPositive r D (by decide) hm hD
  obtain ⟨Y, C, hc, he, hs⟩ := h.2 r P hD
  exact ⟨Y, fun i => MarkedChartSpan.Nodal.withExtra D (A i) P.stable (C i),
    fun i => MarkedChartSpan.Nodal.universal_withExtra D (A i) P.stable (C i) (hc i), he, hs⟩

open WeierstrassProjective

local notation "axis" => actualOnePointNormalizedChartGround
local notation "cubic" => actualOnePointFixedNormalizedEtaleChart

/-- Every stable one-pointed genus-one curve has geometrically irreducible fibres. -/
theorem one_irreducible (r : T ⟶ ground) (P : StableMarkedCurveFamily T 1 1) :
    ActualMarkedIrreducibleFibres P := by
  intro K hK hAlg y
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y (r ≫ Spec.algebraMap ℚ ℂ)
  let : IsIntegral (pullback P.prestable.projection y) :=
    actualStableOnePointField_isIntegral (cartesianStableFamily P y)
  exact irreducibleSpace_of_isIntegral _

/-- Keep both original one-pointed charts, without removing the discriminant. -/
theorem jointIrreducibleAtlas_one :
    JointIrreducibleAtlas (fun _ => Spec (CommRingCat.of ℂ[X])) (fun _ => axis) cubic := by
  refine ⟨fun i => one_irreducible axis (cubic i), ?_⟩
  intro R r D _
  obtain ⟨Y, he, ht, hs, _⟩ := exists_actualStableOnePointEtaleAtlasPullback r D
  let C (i : Bool) := MarkedChartSpan.represented (he i).some
  exact ⟨fun i => (Y i).left, C,
    fun i => MarkedChartSpan.represented_universal (he i).some, ht, hs⟩

/-- Two explicit iterated configuration schemes suffice for every positive number
of ordered marks on an irreducible stable curve of genus one. -/
theorem exists_jointIrreducibleAtlas_genusOne (hn : 1 ≤ n) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 n), JointIrreducibleAtlas U s H := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, _, _, jointIrreducibleAtlas_one⟩
  | succ m hm ih =>
    obtain ⟨B, b, A, hA⟩ := ih
    exact jointIrreducibleAtlas_succ B b A hm hA

end NodalFreshMark

/-- Two genuine families with irreducible fibres give a representable surjective étale chart
on the irreducible genus-one substack for every stable number of ordered marks. -/
theorem exists_actualStableIrreducibleGenusOneEtaleAtlas (n : ℕ) (hn : 1 ≤ n) :
    ∃ (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
      (A : ∀ i, StableMarkedCurveFamily (B i) 1 n),
      (∀ i, ActualMarkedIrreducibleFibres (A i)) ∧
      ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 n),
        ActualMarkedIrreducibleFibres D →
        ∃ Y : ∀ i, Over (pullback r (b i)),
          (∀ i, Nonempty ((actualStableChartComparison r (b i) D (A i)).obj.RepresentableBy
            (Y i))) ∧
          (∀ i, Etale ((Y i).hom ≫ pullback.fst r (b i))) ∧
          ∀ x : R, ∃ (i : Bool) (z : (Y i).left), ((Y i).hom ≫ pullback.fst r (b i)) z = x := by
  obtain ⟨B, b, A, h⟩ := NodalFreshMark.exists_jointIrreducibleAtlas_genusOne hn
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
