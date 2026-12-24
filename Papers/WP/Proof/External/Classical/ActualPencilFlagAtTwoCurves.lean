import Papers.WP.Proof.External.Classical.ActualClosedPencilGeneration
import Papers.WP.Proof.External.Classical.ActualOnePointNefFromCartierFlags

/-! The cofinal pencil criterion from ambient generation and two final curve members. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable [Infinite K] [IsProper q] {M : W.Modules}

/-- Generation and the affine-coordinate condition are tested once on the
ambient pair. Every positive common tensor scale may then be used on a
mixed flag, even with identical terminal curves. -/
theorem PencilFlagAt.of_two_curves
    (hl : HasSectionCover L) (hm : HasGeneratedCharts q M)
    {i j d k n : ℕ} (hn : 0 < n)
    {T U V : Scheme.{0}} {t : T ⟶ W}
    (flag : TwoLineFlag (pencilInverseLine L M i j n) (pencilInverseLine L M 0 1 n)
      (d - (k + 1)) (k - 1) t)
    [IsIntegral T] [IsIntegral U] [IsIntegral V]
    (a : U ⟶ T) (b : V ⟶ T) [IsClosedImmersion a] [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)
    (ha : (Scheme.Modules.pullback t).obj (pencilInverseLine L M i j n) ≅ ideal a)
    (hb : (Scheme.Modules.pullback t).obj (pencilInverseLine L M 0 1 n) ≅ ideal b) :
    PencilFlagAt q L M i j 0 1 d k := by
  let _ := flag.flag.isClosedImmersion
  have hd := hl.pencil hm.cover i j n
  have he := hl.pencil hm.cover 0 1 n
  exact ⟨n, hn, .of_two_curves flag hd.frames he.frames a b da db ha hb
    (hd.pullback t).generated (hm.on_closed_pure_power t L hn)⟩

end WP.NefFoundations
