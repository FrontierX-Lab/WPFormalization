import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropLogarithmic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicActual

/-! The top kappa integral on the unmarked genus-four space, evaluated upstairs.
The class on the actual forgetful chart is the difference of the two log classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.Geometry.Cohomology
open ComplexEtale Pieces Forget Forget.Descent Drop
open Collision (stable_succ)

attribute [local instance] finiteType
attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

variable {g : ℕ} (h₀ : 2 < 2 * g + 0)
local notation "S₀" => arrows h₀
local notation "Y₀" => realDiagram S₀
local notation "T₀" => markedProjection h₀
local notation "V₀" => cover h₀

def relativeLog : (Y₀).evenCohomologyRing :=
  (sourceLog h₀).inEvenRing - (T₀).map.pull (logarithmicConnection h₀).inEvenRing

def relativeDegree (k : ℕ) : ℝ :=
  (Y₀).integrateEven (WP.dimension g 1) ((V₀).pair S₀)
    (@FullInclusion.product 1 _ (Y₀).evenCohomologyCommRing
      (fun _ => relativeLog h₀) (fun _ => k))

private theorem cancel {A : Type} [CommRing A] (s b c : A) (h : s = b + c) : s - b = c :=
  sub_eq_of_eq_add' h

theorem relativeLog_eq : relativeLog h₀ = (sourceConnections h₀ 0).inEvenRing :=
  @cancel _ (Y₀).evenCohomologyCommRing _ _ _ (logarithmic_pull h₀)

theorem relativeDegree_eq (k : ℕ) :
    relativeDegree h₀ k = actualMixed (stable_succ (g := g) (n := 0) h₀) 0 (fun _ => k) := by
  rw [actualMixed_cotangent _ S₀ (atlas _) V₀ (sourceConnections h₀)]
  unfold AtlasUnion.cotangent FullInclusion.degree
  rw [relativeDegree,relativeLog_eq]
  have ha : (fun _ : Fin 1 => (sourceConnections h₀ 0).inEvenRing) =
      (fun i : Fin 1 => (sourceConnections h₀ i).inEvenRing) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [ha]
  rfl

def kappaNine : ℝ := relativeDegree (g := 4) (by decide) 10

theorem relative_intersection (k : ℕ) :
    relativeDegree h₀ k = geometricPsi g [(k : ℤ)] := by
  have hr := stable_succ (g := g) (n := 0) h₀
  rw [relativeDegree_eq,geometricPsi_eq g [(k : ℤ)] hr (by simp)]
  have he : (fun i : Fin 1 => ([(k : ℤ)].get i).toNat) = fun _ => k := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  exact congrArg (actualMixed hr 0) he.symm

theorem kappaNine_eq : kappaNine = geometricPsi 4 [10] :=
  relative_intersection (g := 4) (by decide) 10

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
