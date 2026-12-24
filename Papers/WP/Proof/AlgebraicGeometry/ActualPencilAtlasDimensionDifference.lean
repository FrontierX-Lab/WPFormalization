import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPointDimension

/-! Dimension on a universal comparison through a prescribed common curve. -/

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


open Module PencilGrad

theorem comparison_through (hr : 2 < 2 * g + n) [LocallyOfFiniteType q] [LocallyOfFiniteType p]
    (x : K ⟶ T) (u : K ⟶ S) (he : x ≫ q = u ≫ p)
    (a : cartesianStableFamily G x ⟶ cartesianStableFamily F u) :
    ∃ (Y : Scheme.{0}) (C : MarkedChartSpan q p G F Y) (z : K ⟶ Y),
      C.Universal ∧ LocallyOfFiniteType C.left ∧ z ≫ C.left = x ∧ z ≫ C.right = u := by
  obtain ⟨P, ⟨e⟩, _, hl, _⟩ := exists_actualStableChartPullback q p G F hr
  let w : Over.mk (pullback.lift x u he) ⟶ P :=
    e.homEquiv.symm ((actualStableChartPointEquiv q p G F x u he).symm a)
  have hw : w.left ≫ P.hom = pullback.lift x u he := Over.w w
  refine ⟨P.left, MarkedChartSpan.represented e, w.left, MarkedChartSpan.represented_universal e,
    inferInstanceAs (LocallyOfFiniteType (P.hom ≫ pullback.fst q p)), ?_, ?_⟩
  · change w.left ≫ P.hom ≫ pullback.fst q p = x
    rw [← Category.assoc, hw, pullback.lift_fst]
  change w.left ≫ P.hom ≫ pullback.snd q p = u
  rw [← Category.assoc, hw, pullback.lift_snd]

theorem comparison_fibre (hr : 2 < 2 * g + n) (x : K ⟶ T) (hx : x ≫ q = 𝟙 K)
    (C : MarkedChartSpan q p G F W) (hc : C.Universal) [Smooth C.left]
    (z : K ⟶ W) (hz : z ≫ C.left = x) {d : ℕ}
    (hd : ∀ {P : Scheme.{0}}
      (B : MarkedChartSpan (𝟙 K) p (cartesianStableFamily G x) F P),
        B.Universal → SmoothOfRelativeDimension d B.left) : AtDim C.left z d := by
  obtain ⟨P, ⟨e⟩, _⟩ := exists_actualStableChartPullback (x ≫ q) p
    (cartesianStableFamily G x) F hr
  let B := MarkedChartSpan.represented e
  have hb : B.Universal := MarkedChartSpan.represented_universal e
  obtain ⟨v, hv⟩ := C.universal_pullback_left x B hc hb
  have h : ∀ {Y : Scheme.{0}}
      (L : MarkedChartSpan (x ≫ q) p (cartesianStableFamily G x) F Y),
        L.Universal → SmoothOfRelativeDimension d L.left := by
    rw [hx]
    exact hd
  exact AtDim.fibre x hz hv (h B hb)

/-- Comparing the two projections at the same point, one smooth and the other étale. -/
theorem comparison_difference (hr : 2 < 2 * g + n) (m : ℕ)
    {d e : ℕ} [SmoothOfRelativeDimension d q] (hN : Normalized q G)
    (x : K ⟶ T) (hx : x ≫ q = 𝟙 K)
    (u : K ⟶ (models hr m).base) (hu : u ≫ (models hr m).ground = 𝟙 K)
    (a : cartesianStableFamily G x ⟶ cartesianStableFamily (models hr m).family u)
    (w : param m g →ₐ[ℂ] ℂ) (hw : u ≫ baseTable hr m = sp w.toRingHom)
    (hd : ∀ {P : Scheme.{0}}
      (B : MarkedChartSpan (𝟙 K) (models hr m).ground (cartesianStableFamily G x)
        (models hr m).family P), B.Universal → SmoothOfRelativeDimension e B.left) :
    e + d = finrank ℂ (tangent (algebraMap ℂ (param m g)) w.toRingHom) + n := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  obtain ⟨Y, C, z, hc, hl, hz, hz'⟩ :=
    comparison_through hr x u (hx.trans hu.symm) a
  have : Smooth C.left := PencilSlice.smooth _ _
    (ExistsExtension.condition (extension hr m) hr C hc)
  have : Etale C.right := hN _ _ C.flip (C.universal_flip hc)
  have ht := comparison_fibre hr x hx C hc z hz hd
  have h₁ := ht.comp (AtDim.of_smooth (f := q) (d := d) (z ≫ C.left))
  rw [C.comm, congrArg (fun f => C.right ≫ f) (table_ground hr m), ← Category.assoc] at h₁
  have h₂ : AtDim (baseTable hr m) (z ≫ C.right) n := by
    rw [hz']
    exact AtDim.baseTable_dimension hr m u hu
  have h₃ := (AtDim.etale C.right z).comp h₂
  rw [zero_add] at h₃
  have : Algebra.FiniteType ℂ (param m g) := param_finiteType m g
  exact AtDim.scalar (C.right ≫ baseTable hr m) w
    (by rw [← Category.assoc, hz', hw]) h₃ h₁


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
