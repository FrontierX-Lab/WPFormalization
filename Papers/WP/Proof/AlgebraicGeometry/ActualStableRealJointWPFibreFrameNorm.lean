import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedWeight

/-! Canonical frame weights specialize to the original cotangent transition on each span. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface

variable (U V : UniformizesCurves hr)

def cotangentWeight (r : unit K₀ ≅ markedCotangent F 0) : ℝ :=
  (atMarkDisc hr F).weight hr (chart_exists F 0).some r U

theorem cotangentWeight_pos (r : unit K₀ ≅ markedCotangent F 0) :
    0 < cotangentWeight hr U r :=
  (atMarkDisc hr F).weight_pos hr (chart_exists F 0).some r U

theorem cotangentWeight_change (e : F ≅ G) (r : unit K₀ ≅ markedCotangent F 0)
    (s : unit K₀ ≅ markedCotangent G 0) :
    cotangentWeight hr U r =
      Complex.normSq (AtMark.frameFactor e r s) * cotangentWeight hr V s :=
  (atMarkDisc hr F).weight_change hr (atMarkDisc hr G) e
    (chart_exists F 0).some (chart_exists G 0).some r s U V

variable {X Y : Scheme.{0}} {A : StableMarkedCurveFamily X g (n + 1)}
    {B : StableMarkedCurveFamily Y g (n + 1)}
    {p : K₀ ⟶ X} {q : K₀ ⟶ Y}

def fibreFrame (p : K₀ ⟶ X) (r : unit X ≅ markedCotangent A 0) :
    unit K₀ ≅ markedCotangent (cartesianStableFamily A p) 0 := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso A p 0
  exact framePullback p r ≪≫ asIso (stableMarkedCotangent_baseChangeMap A p 0)

theorem fibreFrame_factor (a : cartesianStableFamily A p ⟶ cartesianStableFamily B q)
    (r : unit X ≅ markedCotangent A 0) (s : unit Y ≅ markedCotangent B 0) :
    AtMark.frameFactor (asIso a) (fibreFrame p r) (fibreFrame q s) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (markedCotangentTransition a 0 r s).val := by
  have he : (fibreFrame p r ≪≫ stableMarkedCotangent_iso a 0 ≪≫ (fibreFrame q s).symm) =
      (framePullback p r ≪≫ markedCotangentOnSpan a 0 ≪≫ (framePullback q s).symm) := by
    apply Iso.ext
    simp only [fibreFrame, markedCotangentOnSpan, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Category.assoc]
  unfold AtMark.frameFactor markedCotangentTransition
  rw [asIso_hom, he]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
