import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAffineAnalyticChart

/-! The holomorphic rank-four transition on the actual complex isomorphism scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

open WP.Geometry.Prestable StableReal ComplexEtale Filter
open scoped _root_.Topology

local notation "st" => Newton.stable

namespace Chart

variable {i j : Charts st} (x : (families st i).base) (y : (families st j).base)

abbrev scheme := (overlap st i j (patch i x).inc (patch j y).inc).W

abbrev source := (overlap st i j (patch i x).inc (patch j y).inc).span.left

abbrev target := (overlap st i j (patch i x).inc (patch j y).inc).span.right

def value (v : Point (scheme x y)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (matrix i j x y).map (complexPointEval v)

def reverseValue (v : Point (scheme x y)) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((right x y).matrix (left x y)).map (complexPointEval v)

theorem value_inverse (v : Point (scheme x y)) :
    value x y v * reverseValue x y v = 1 ∧ reverseValue x y v * value x y v = 1 := by
  obtain ⟨h,k⟩ := inverse x y
  exact ⟨by simpa only [map_mul, map_one] using!
    congrArg (complexPointEval v).mapMatrix h, by
    simpa only [map_mul, map_one] using! congrArg (complexPointEval v).mapMatrix k⟩

def gl (v : Point (scheme x y)) : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  ⟨value x y v, reverseValue x y v, (value_inverse x y v).1, (value_inverse x y v).2⟩

theorem value_triple (v : Point (scheme x y)) (c : Leg (comparison i j x y).projection) :
    value x y v * ((right x y).matrix c).map (complexPointEval v) =
      ((left x y).matrix c).map (complexPointEval v) := by
  simpa only [map_mul] using! congrArg (complexPointEval v).mapMatrix (triple x y c)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

theorem holomorphic {b : V → Point (scheme x y)} (h : AnalyticPoints b z) :
    ∀ᶠ w in 𝓝 z, ∀ a d : Fin 4,
      AnalyticAt ℂ (fun t => value x y (b t) a d) w ∧
      AnalyticAt ℂ (fun t => reverseValue x y (b t) a d) w := by
  filter_upwards [show RegularNear (fun t => complexPointEval (b t)) z from h] with w hw
  exact fun a d => ⟨hw (matrix i j x y a d), hw ((right x y).matrix (left x y) a d)⟩

theorem lift [CompleteSpace V] {a : V → Point (Spec (patch i x).ring)}
    (ha : AnalyticPoints a z) {v : Point (scheme x y)} (hv : v ≫ source x y = a z) :
    ∃ b : V → Point (scheme x y), PointLift (source x y) a z v b ∧
      AnalyticPoints (fun t => b t ≫ target x y) z ∧
      ∀ᶠ w in 𝓝 z, ∀ m n : Fin 4,
        AnalyticAt ℂ (fun t => value x y (b t) m n) w ∧
        AnalyticAt ℂ (fun t => reverseValue x y (b t) m n) w := by
  let D := overlap st i j (patch i x).inc (patch j y).inc
  let _ : Etale (source x y) := D.left
  let _ : IsAffine (scheme x y) := D.isAffine st
  obtain ⟨b,hb⟩ := affine_lift _ ha hv
  exact ⟨b,hb,hb.analytic.comp _,holomorphic x y hb.analytic⟩

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Hodge
