import Papers.WP.Proof.AlgebraicGeometry.ActualRationalSmoothTwoComponentScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasDimensionComparison

/-! Relative dimension on actual étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark

open WeierstrassProjective

theorem Witness.trinion (q : T ⟶ K) (D : StableMarkedCurveFamily T 0 3)
    (hT : Nonempty T) : Witness 0 q D := by
  obtain ⟨Y, ⟨e⟩, hi⟩ := actualStableTrinionChartPullback q D
  let C := MarkedChartSpan.represented e
  have : IsIso C.left := hi
  exact ⟨K, 𝟙 _, actualStableTrinionChart, _, C, inferInstance,
    MarkedChartSpan.represented_universal e, inferInstance,
    ⟨inv C.left (Classical.choice hT)⟩⟩

theorem Witness.elliptic (q : T ⟶ K) (D : StableMarkedCurveFamily T 1 1)
    (hT : Nonempty T) : Witness 1 q D := by
  obtain ⟨P, C, hc, he, hs⟩ := jointIrreducibleAtlas_one.2 q D (one_irreducible q D)
  obtain ⟨i, z, _⟩ := hs (Classical.choice hT)
  have hd : SmoothOfRelativeDimension 1 actualOnePointNormalizedChartGround := by
    have h : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Polynomial ℂ) :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h)
  exact ⟨_, _, _, P i, C i, hd, hc i, he i, ⟨z⟩⟩

theorem Witness.rational_irreducible (hn : 3 ≤ n) (q : T ⟶ K)
    (D : StableMarkedCurveFamily T 0 n) (hT : Nonempty T)
    (h : ActualMarkedIrreducibleFibres D) : Witness (n - 3) q D := by
  simpa using Witness.select hn D (actualSelectedThreeStable q _ D h)
    (fun E => Witness.trinion q E hT)

theorem Witness.genusOne_irreducible (hn : 1 ≤ n) (q : T ⟶ K)
    (D : StableMarkedCurveFamily T 1 n) (hT : Nonempty T)
    (h : ActualMarkedIrreducibleFibres D) : Witness n q D := by
  have hw := Witness.select hn D (actualSelectedOneStable q _ D (by decide) h)
    (fun E => Witness.elliptic q E hT)
  rw [show 1 + (n - 1) = n by omega] at hw
  exact hw

/-- The original rational family only needs to meet the two-component open
after *some* nonempty base change. No uniform choice of four marks is required. -/
theorem Witness.rational_two (hn : 4 ≤ n) (q : T ⟶ K)
    (D : StableMarkedCurveFamily T 0 n) (s : R ⟶ T) (x : R)
    (h : SelectedChart.TwoComponents (cartesianStableFamily D s)) :
    Witness (n - 3) q D := by
  obtain ⟨A, _, _, _, hd, _, ha⟩ := RationalGluing.smooth_two_component_scheme hn
  obtain ⟨P, ⟨e⟩, _, he, hf, _⟩ := ha q D
  obtain ⟨z, _⟩ := (hf s).mp h ⟨x, rfl⟩
  exact ⟨_, _, _, _, MarkedChartSpan.represented e, hd, MarkedChartSpan.represented_universal e,
    he, ⟨z⟩⟩

/-- Dimension zero on every smooth étale chart of the stack of stable trinions. -/
theorem trinion_dimension (D : StableMarkedCurveFamily T 0 3) [Smooth q]
    (h : Normalized q D) : SmoothOfRelativeDimension 0 q :=
  dimension_of_witness (by decide) h (fun _ hT => Witness.trinion _ _ hT)

/-- The statement includes the nodal cubic. -/
theorem elliptic_dimension (D : StableMarkedCurveFamily T 1 1) [Smooth q]
    (h : Normalized q D) : SmoothOfRelativeDimension 1 q :=
  dimension_of_witness (by decide) h (fun _ hT => Witness.elliptic _ _ hT)

theorem four_dimension (D : StableMarkedCurveFamily T 0 4) [Smooth q]
    (h : Normalized q D) : SmoothOfRelativeDimension 1 q := by
  apply dimension_of_witness (by decide) h
  intro U hU
  let E := cartesianStableFamily D U.ι
  obtain ⟨A, ha, _, hd⟩ := RationalGluing.smooth_chart (Function.Embedding.refl (Fin 4))
  obtain ⟨P, C, hc, he⟩ := ha.classify (U.ι ≫ q) E E.stable
  exact ⟨_, _, _, P, C, hd, hc, inferInstance, ⟨inv C.left (Classical.choice hU)⟩⟩


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
