import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedFibreComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSpecialConic

/-! Preserve three special points on every component at a single modification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

open Generic RelativeP1 ConicContraction AxisChart

variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K]
    {S Y T V M : Scheme.{0}} {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p]
    {z : Spec (CommRingCat.of R) ⟶ S} (F : AxisChart p z)
    (d : R) (D : Patch F.inc F.away.ι (F.projection d)) (φ : R →+* K)

local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "β" => Spec.map (CommRingCat.ofHom φ)
local notation "k" => Spec (CommRingCat.of K)
local notation "N" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "C" => BaseChange.Fibre ℂ K (σ)
local notation "N'" => BaseChange.polynomialChart ℂ K (σ) true
local notation "α" => conicChange ℂ R (ρ) K φ (σ) rfl
local notation "G" => BaseChange.structureMorphism ℂ K (σ)
local notation "L" => RelativeP1.Line ℂ K (σ)
local notation "q" => RelativeP1.toBase ℂ K (σ)
local notation "Q" => RelativeP1.toBase ℂ R (ρ)

open UnitConicP1

local notation "o" => IsLocalRing.closedPoint K

set_option maxHeartbeats 900000 in
-- Use the split conic and the invertible smoothing parameter in the two cases.
theorem local_shape :
    ∃ m : (C) ⟶ (L), IsPullback (α) m (contract d) (lineMap (ρ) φ) ∧
      m ≫ (q) = (G) ∧ Shape m ((value (0 : K) ≫ (N')) o) ((value (1 : K) ≫ (N')) o) := by
  by_cases he : (σ) X = 0
  · obtain ⟨hs, hi, hE, hW, hn, h⟩ := special_conic (σ) he
    exact ⟨morphism ℂ K (σ) false, Clean.base_change (ρ) φ, over_base _ _ _ _,
      hs, Or.inr ⟨SepTree.Exceptional.centre (σ), hi, hE, hW, hn, (h 0).1,
        (h 1).1, (h 0).2, (h 1).2⟩⟩
  have hu : IsUnit (BaseChange.scalarValue ℂ K (σ)) := isUnit_iff_ne_zero.mpr he
  obtain ⟨a, ha⟩ := hu
  let e := conicIso ℂ K (σ) a ha
  refine ⟨e.hom, conic_square (ρ) φ a ha, conicIso_hom_ground _ _ _ _ _, ?_,
    Or.inl e.hom.isOpenEmbedding.injective⟩
  intro x
  exact ⟨e.inv x, congrArg (fun g => g x) e.inv_hom_id⟩

set_option maxHeartbeats 1000000 in
-- Compare the field fibre using the actual cartesian squares of the modification.
theorem step {I : Type} {r : T ⟶ S} {x : T ⟶ k}
    (hr : IsPullback r x p (β))
    {s : Y ⟶ D.src} {f : Y ⟶ T} (hf : IsPullback s f D.down r)
    {w : I → (Spec (CommRingCat.of R) ⟶ D.src)}
    (pair : ∃ i k', TailPair F d D (w i) (w k'))
    (u : I → (k ⟶ T)) (hu : ∀ i, u i ≫ r = β ≫ w i ≫ D.down)
    (hu' : ∀ i, u i ≫ x = 𝟙 _)
    (v : I → (k ⟶ Y)) (hv : ∀ i, v i ≫ s = β ≫ w i)
    (hv' : ∀ i, v i ≫ f ≫ x = 𝟙 _) (ht : All (fun i => u i o)) :
    All (fun i => v i o) := by
  obtain ⟨m, hm, hg, hs⟩ := local_shape d φ
  obtain ⟨i, j, hp⟩ := pair
  obtain ⟨h₁, h₂⟩ := fibre_compare F d D φ hr hf hm hg hs hp v hv hv'
  have : IsProper f := MorphismProperty.of_isPullback hf (D.proper F.cover)
  have h (i : I) : v i ≫ f = u i := by
    apply hr.hom_ext
    · rw [Category.assoc, ← hf.w, ← Category.assoc, hv, Category.assoc, hu]
    rw [Category.assoc, hv', hu']
  exact lift f.continuous f.isClosedMap h₁ (fun i => congrArg (fun g => g o) (h i)) h₂ ht

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
