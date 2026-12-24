import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCompositeTransition

/-! From the conormal transitions on the common base to genuine curve arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.SectionConormal
open Pieces
variable {i j : Index copies} {x y : Model 1}

local notation "J" => Scheme.Modules.pullbackComp
local notation "morph" => commonToLine ℂ
local notation "piece" => GlobalConormal.commonBaseMap ℂ
local notation "K₀" => ThreePatchBase.Common ℂ


def localFrame (i : Fin 3) (m : Fin 4) :
    unit (A) ≅ (Scheme.Modules.pullback (patch ℂ i)).obj (markedCotangent (model) m) :=
  (GlobalConormal.psi_chartFrame ℂ i m).symm

theorem coefficient (a : system.curve i x ⟶ system.curve j y) (m : Fin 4)
    (z : Point (X)) (h : parameter i x = z) (e : parameter j y = z) :
    scalarOf a m = complexPointEval (𝟙 (K)) (unitIsoCoefficient
      (pathFrame (point x) (patch ℂ (which i)) z h (localFrame (which i) m) ≪≫
        (pathFrame (point y) (patch ℂ (which j)) z e (localFrame (which j) m)).symm)).val := by
  have t := composite_transition (model) (patch ℂ (which i)) (point x) m
    (patch ℂ (which j)) (point y) z h e (localFrame (which i) m) (localFrame (which j) m) a
  have u := t ((actualStableGenusZero_subsingleton _ _ (𝟙 (K)) (by decide)).elim _ _)
  exact congrArg (fun b : Γ((K), ⊤)ˣ => complexPointEval (𝟙 (K)) b.val) u

theorem through_common (z : Point (K₀)) (m : Fin 4) (k : Fin 3) (s : Point (A))
    (hs : z ≫ piece k = s) (h : s ≫ patch ℂ k = z ≫ morph) :
    pathFrame s (patch ℂ k) (z ≫ morph) h (localFrame k m) =
      comparedFrame z (GlobalConormal.commonPsiFrame ℂ k m).symm
        ((J z (morph)).app (GlobalConormal.psiCandidate ℂ m)) := by
  subst s
  rw [oldCommonFrame_inverse]
  refine Eq.trans (pathFrame_paste z (piece k) (patch ℂ k) (morph)
    (GlobalConormal.commonBaseMap_triangle ℂ k) _ rfl (localFrame k m)).symm ?_
  apply Iso.ext
  simp [comparedFrame,pathFrame,Scheme.Modules.pullbackCongr,localFrame]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
