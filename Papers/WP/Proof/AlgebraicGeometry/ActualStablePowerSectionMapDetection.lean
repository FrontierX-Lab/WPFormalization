import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerEqualizer
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerTestRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! Original homogeneous sections detect relative morphisms through affine tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
open scoped DirectSum

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase

variable {g n : ℕ}

section Source

variable {D : Type} [CommRing D] (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)

private abbrev O (i : Fin (frames G).size) := ((frames G).opens i).val
private abbrev u (i j : Fin (frames G).size) : Γ(G.prestable.curve, O G i ⊓ O G j) :=
  actualOpenFrameTransition (O G) (frames G).frame i j
private abbrev inclusion (d : ℕ) :=
  actualAffineSectionRing_gradeInclusion G.prestable.projection (O G) (u G) d

private theorem killedByTest {T : Type} [CommRing T]
    (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D)) (d : ℕ)
    (s : actualZariskiLinePowerSections (O G) (u G) d)
    (h : ∀ i, (pullback.fst G.prestable.projection b).app
      ((⊤ : G.prestable.curve.Opens) ⊓ O G i) (s.val i) = 0) :
    pull G b (inclusion G d s) = 0 := by
  have he : pull G b = actualRankOneSectionRing_groundPullbackToFrames
      (O G) (frames G).frame (O (cartesianStableFamily G b))
      (frames (cartesianStableFamily G b)).frame
      G.prestable.projection (pullback.snd G.prestable.projection b)
      (pullback.fst G.prestable.projection b)
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase G b)
      (frames G).covers (frames (cartesianStableFamily G b)).covers := by
    rfl
  have hx := actualFramedPowerTest_ground_zero (O G) (frames G).frame
    (O (cartesianStableFamily G b)) (frames (cartesianStableFamily G b)).frame
    G.prestable.projection (pullback.snd G.prestable.projection b)
    (pullback.fst G.prestable.projection b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase G b)
    (frames G).covers (frames (cartesianStableFamily G b)).covers d s h
  -- Compare the homomorphisms before unfolding their application on a full section ring.
  have hz := RingHom.mem_ker.mpr hx
  rw [← he] at hz
  exact RingHom.mem_ker.mp hz

/-- Positive-degree section tests detect two relative morphisms of the original
stable curve into a separated target. -/
theorem actualStablePowerSectionTests_hom_ext [Algebra ℂ D] (hRange : 2 < 2 * g + n)
    {Y : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of D)) [IsSeparated q]
    (f f' : G.prestable.curve ⟶ Y) (hf : f ≫ q = G.prestable.projection)
    (hf' : f' ≫ q = G.prestable.projection) (m : ℕ)
    (detect : ∀ d, m ≤ d → ∀ a ∈ grade G (frames G) d,
      (∀ (T : Type) [CommRing T] (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D)),
        pullback.fst G.prestable.projection b ≫ f = pullback.fst G.prestable.projection b ≫ f' →
        pull G b a = 0) → a = 0) : f = f' := by
  let : IsProper G.prestable.projection := G.prestable.proper
  let : G.prestable.curve.IsSeparated :=
    ⟨by rw [← terminal.comp_from G.prestable.projection]; infer_instance⟩
  refine actualPositivePowerEqualizer_hom_ext G.prestable.projection q f f' hf hf'
    (O G) (u G) ?_ ?_ (fun i j => (actualOpenFrameTransition (O G) (frames G).frame i j).isUnit)
    (actualStableComplexLogarithmicProj_affinePositiveCover G (frames G) hRange) m ?_
  · intro i
    rw [top_inf_eq]
    exact ((frames G).opens i).property
  · intro i j
    rw [top_inf_eq]
    exact ((frames G).opens i).property.inf ((frames G).opens j).property
  · intro d hd s hs
    have hmem : inclusion G d s ∈ grade G (frames G) d := by
      rw [actualStableLogarithmicSectionAlgebra_grade_arbitraryBase,
        actualAffineSectionRing_grade_eq_range]
      exact ⟨s, rfl⟩
    have hzero : inclusion G d s = 0 := by
      apply detect d hd _ hmem
      intro T _ b hb
      exact killedByTest G b d s (hs _ _ hb)
    have hi : Function.Injective (inclusion G d) :=
      DirectSum.of_injective
        (β := fun l => (actualAffinePowerSections G.prestable.projection (O G) (u G) l : Type)) d
    exact hi (hzero.trans (map_zero _).symm)

end Source

end WP.AlgebraicGeometry.MarkedCurves
