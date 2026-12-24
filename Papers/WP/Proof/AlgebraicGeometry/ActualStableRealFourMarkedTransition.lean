import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedOverlap

/-! The pointwise factor in the fundamental pairing is the original matching unit. -/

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


theorem overlap_coefficient (a : system.curve i x ⟶ system.curve j y) (m : Fin 4)
    (z : Point (K₀)) (hx : z ≫ piece (which i) = point x)
    (hy : z ≫ piece (which j) = point y) :
    scalarOf a m =
      complexPointEval z (GlobalConormal.matchingUnit ℂ (which i) (which j) m).val := by
  have h (k : Fin 3) (s : Point (A)) (e : z ≫ piece k = s) :
      s ≫ patch ℂ k = z ≫ morph := by
    subst s
    exact (Category.assoc _ _ _).trans
      (congrArg (z ≫ ·) (GlobalConormal.commonBaseMap_triangle ℂ k))
  rw [coefficient a m (z ≫ morph) (h _ _ hx) (h _ _ hy),
    through_common z m _ _ hx,through_common z m _ _ hy,comparedFrame_matching_units]
  change (complexPointEval (𝟙 (K))).comp z.appTop.hom
    (GlobalConormal.matchingUnit ℂ (which i) (which j) m).val = _
  rw [eval_comp, Category.id_comp]

theorem same_coefficient (a : system.curve i x ⟶ system.curve j y) (m : Fin 4)
    (h : which i = which j) (he : x = y) : scalarOf a m = 1 := by
  subst y
  have e : parameter i x = parameter j x := by rw [parameter,parameter,h]
  rw [coefficient a m _ e rfl]
  have eq : pathFrame (point x) (patch ℂ (which i)) (parameter j x) e (localFrame (which i) m) =
      pathFrame (point x) (patch ℂ (which j)) (parameter j x) rfl (localFrame (which j) m) := by
    suffices ∀ l : Fin 3, l = which j → ∀ E : point x ≫ patch ℂ l = parameter j x,
        pathFrame (point x) (patch ℂ l) (parameter j x) E (localFrame l m) =
          pathFrame (point x) (patch ℂ (which j)) (parameter j x) rfl (localFrame (which j) m)
      from this _ h e
    intro l hl E
    subst l
    rfl
  rw [eq,Iso.self_symm_id]
  exact map_one (complexPointEval (𝟙 (K)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
