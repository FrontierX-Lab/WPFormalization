import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexUniversalPowerBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! The literal pullbacks of a single high-degree basis form a basis of the same
homogeneous component in the chosen frames at every affine test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

private theorem imageBasis {K V W : Type} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : ℕ} (b : Module.Basis (Fin r) K V)
    (j : V →ₗ[K] W) (hj : Function.Injective j) (P : Submodule K W)
    (hp : j.range = P) (u : Fin r → W) (hu : ∀ i, u i = j (b i)) :
    (∀ i, u i ∈ P) ∧ LinearIndependent K u ∧ Submodule.span K (Set.range u) = P := by
  have he : u = j ∘ b := funext hu
  rw [he, ← hp]
  refine ⟨fun i => ⟨b i, rfl⟩, b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

private theorem gradeBasis {K : Type} [CommRing K] {Y : Scheme.{0}} {ι : Type}
    (p : Y ⟶ Spec (CommRingCat.of K)) (O : ι → Y.Opens)
    (w : ∀ i j, Γ(Y, O i ⊓ O j)) (d : ℕ) {r : ℕ}
    (b : Module.Basis (Fin r) K (actualAffinePowerSections p O w d))
    {B : Type} [CommRing B] [Algebra K B]
    (e : actualAffineSectionRing p O w ≃ₐ[K] B) (P : Submodule K B)
    (hp : ∀ x, e x ∈ P ↔ x ∈ actualAffineSectionRing_grade p O w d)
    (u : Fin r → B)
    (hu : ∀ i, u i = e (actualAffineSectionRing_gradeInclusion p O w d (b i))) :
    (∀ i, u i ∈ P) ∧ LinearIndependent K u ∧ Submodule.span K (Set.range u) = P := by
  let j := actualAffineSectionRing_gradeInclusion p O w d
  have hj : Function.Injective j :=
    DirectSum.of_injective (β := fun k => (actualAffinePowerSections p O w k : Type)) d
  refine imageBasis b (e.toLinearMap.comp j) (e.injective.comp hj) P ?_ u hu
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [hp, actualAffineSectionRing_grade_eq_range]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, e.injective hv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

section Reframe
variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι κ : Type}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of T)} {f : Y ⟶ X}
    (H : IsPullback f p q (Spec.algebraMap R T))
    (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens) (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev transition (i j : ι) : Γ(X, O i ⊓ O j) :=
  actualOpenFrameTransition O F i j
private abbrev invOpens (i : ι) := f ⁻¹ᵁ O i
private abbrev invCoeff := actualZariskiGluedLine_restrictTransition O (transition O F) f
private abbrev framePower (d : ℕ) :=
  actualZariskiGluedLine O (fun i j => transition O F i j ^ d)
private abbrev invPower (d : ℕ) :=
  actualZariskiGluedLine (invOpens (f := f) O) (fun i j => invCoeff (f := f) O F i j ^ d)

set_option maxHeartbeats 1200000 in
-- The power comparison and the ring comparison use the same inverse-image coordinates.
private theorem reframedBasis (d : ℕ) {r : ℕ}
    (b : Module.Basis (Fin r) R (actualAffinePowerSections q O (transition O F) d))
    (c : Module.Basis (Fin r) T (actualAffinePowerSections p (invOpens (f := f) O)
      (invCoeff (f := f) O F) d))
    (hc : ∀ i, c i = actualGroundPullbackSection q p f H.w (framePower O F d)
      (invPower (f := f) O F d) (actualZariskiLinePower_pullbackIso O F f hO d).hom ⊤ (b i)) :
    let w := fun i => actualRankOneSectionRing_groundPullbackToFrames O F P G q p f e hO hP
      (actualAffineSectionRing_gradeInclusion q O (transition O F) d (b i))
    let D := actualAffineSectionRing_grade p P (transition P G) d
    (∀ i, w i ∈ D) ∧ LinearIndependent T w ∧ Submodule.span T (Set.range w) = D := by
  intro w D
  let η := actualRankOneSectionRing_groundReframePullback O F P G p f e hO hP
  refine gradeBasis p (invOpens (f := f) O) (invCoeff (f := f) O F) d c η D
    (actualRankOneSectionRing_groundReframePullback_mem_grade O F P G p f e hO hP d) w ?_
  intro i
  let a := b i
  let t := actualZariskiLinePowerSections_pullback O (transition O F) f d a
  have h : c i = t := by
    rw [hc]
    apply Subtype.ext
    funext j
    exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F f hO d a j
  rw [h]
  let x := actualAffineSectionRing_gradeInclusion q O (transition O F) d a
  have h₁ : actualRankOneSectionRing_groundPullbackToFrames O F P G q p f e hO hP x =
      η (actualAffineSectionRing_pullback q O (transition O F) p f H x) :=
    DFunLike.congr_fun
      (actualRankOneSectionRing_pullbackToFrames_eq_reframePullback O F f e hO P G hP) x
  refine h₁.trans ?_
  apply congrArg η
  exact actualZariskiLineSectionRing_pullback_of O (transition O F) f d a

end Reframe

section FiniteBasis

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase

private abbrev chartOpens {A : Type} [CommRing A]
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    (i : Fin (C D).size) := ((C D).opens i).val

set_option maxHeartbeats 1500000 in
-- Retain the chosen frames on both original curves and the actual Cartesian projection.
/-- One homogeneous family in the original ring gives a basis of the corresponding
degree in the chosen section ring after every affine change of base. -/
theorem exists_actualStableComplexPower_chosenFrameBasis (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∃ r : ℕ, ∃ u : Fin r → ringOf F,
      (∀ i, u i ∈ grade F (C F) d) ∧ LinearIndependent R u ∧
      Submodule.span R (Set.range u) = grade F (C F) d ∧
      ∀ (T : Type) [CommRing T] [Algebra R T],
        let a := Spec.algebraMap R T
        let G := cartesianStableFamily F a
        let v := fun i => pull F a (u i)
        (∀ i, v i ∈ grade G (C G) d) ∧ LinearIndependent T v ∧
          Submodule.span T (Set.range v) = grade G (C G) d := by
  obtain ⟨m, hm⟩ := exists_actualStableComplexPower_universalBasis F (C F) hRange
  refine ⟨m, ?_⟩
  intro d hd
  obtain ⟨r, b, hb⟩ := hm d hd
  let q := F.prestable.projection
  let w := transition (chartOpens F) (C F).frame
  let u (i : Fin r) : ringOf F :=
    actualAffineSectionRing_gradeInclusion q (chartOpens F) w d (b i)
  have h := gradeBasis q (chartOpens F) w d b (AlgEquiv.refl : ringOf F ≃ₐ[R] ringOf F)
    (grade F (C F) d) (fun _ => Iff.rfl) u (fun _ => rfl)
  refine ⟨r, u, h.1, h.2.1, h.2.2, ?_⟩
  intro T _ _
  let a := Spec.algebraMap R T
  let G := cartesianStableFamily F a
  let f := pullback.fst q a
  let H := IsPullback.of_hasPullback q a
  obtain ⟨c, hc⟩ := hb T _ _ _ H _
    (actualZariskiLinePower_pullbackIso (chartOpens F) (C F).frame f (C F).covers d)
  have hFrames := reframedBasis (q := q) (p := G.prestable.projection) (f := f) (r := r)
    H (chartOpens F) (C F).frame (chartOpens G) (C G).frame
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F a)
    (C F).covers (C G).covers d b c hc
  exact hFrames

end FiniteBasis

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
