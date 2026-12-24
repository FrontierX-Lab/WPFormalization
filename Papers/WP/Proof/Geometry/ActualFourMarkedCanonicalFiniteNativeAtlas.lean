import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalNativeAtlas
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNodeIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasChoice

/-! The actual canonical module can be computed with precisely the
original X, Y and Z affine charts of the marked conic. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K
private abbrev q := structureMorphism K ≫ (markedBaseIso K).hom

private def groundPoint : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩

private def infinityPoint : Spec (CommRingCat.of (Polynomial (S K))) :=
  Spec.map (CommRingCat.ofHom (((markedZNodeEvaluation K).comp (zGround K)).comp
    (evalRingHom (0 : S K)))) (groundPoint K)

private def nodePoint : Spec (CommRingCat.of (markedZRing K)) :=
  Spec.map (CommRingCat.ofHom (markedZNodeEvaluation K)) (groundPoint K)

private def framePoint (i : Fin 3) : Family K :=
  Fin.cases (markedPolynomialChart K false (infinityPoint K))
    (fun j => Fin.cases (markedPolynomialChart K true (infinityPoint K))
      (fun _ => markedZChart K (nodePoint K)) j) i

/-- The indexed native canonical atlas keeps one frame for each of the
three literal affine charts, with their actual original orientations. -/
def actualFourMarkedCanonicalFiniteNativeFrames (i : Fin 3) :
    ActualRelativeCanonicalModuleFrame (q K) (framePoint K i) := by
  refine Fin.cases ?_ ?_ i
  · exact actualFourMarkedInfinityCanonicalOrientedFrame K false _ ⟨infinityPoint K, rfl⟩
  intro j
  refine Fin.cases ?_ ?_ j
  · exact actualFourMarkedInfinityCanonicalOrientedFrame K true _ ⟨infinityPoint K, rfl⟩
  intro k
  refine Fin.cases ?_ ?_ k
  · exact actualFourMarkedNodeCanonicalOrientedFrame K _ ⟨nodePoint K, rfl⟩
  intro l
  exact l.elim0

/-- The three canonical frames cover the original conic by its literal
projective X, Y and Z charts. -/
theorem actualFourMarkedCanonicalFiniteNativeFrames_open (i : Fin 3) :
    (actualFourMarkedCanonicalFiniteNativeFrames K i).originalOpen = familyChart K i := by
  fin_cases i
  · exact nativeChart_range K 0
  · exact nativeChart_range K 1
  · exact nativeChart_range K 2

/-- The every-point atlas and the finite three-chart atlas give the same
actual canonical module by the comparison of their original frames. -/
def actualFourMarkedCanonicalFiniteNativeAtlasIso [((Family K) : Scheme).IsSeparated] :
    actualCanonicalModuleAtlasLine (actualFourMarkedCanonicalNativeFrames K) ≅
      actualCanonicalModuleIndexedLine (actualFourMarkedCanonicalFiniteNativeFrames K) := by
  apply actualCanonicalModuleIndexedLine_choiceIso
  · apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (actualFourMarkedCanonicalNativeFrames K x).originalOpen_mem⟩
  · change (⨆ i : Fin 3, (actualFourMarkedCanonicalFiniteNativeFrames K i).originalOpen) = ⊤
    exact (congrArg iSup (funext (actualFourMarkedCanonicalFiniteNativeFrames_open K))).trans
      (familyCharts_cover K)

end WP.Geometry.GlobalConormal
