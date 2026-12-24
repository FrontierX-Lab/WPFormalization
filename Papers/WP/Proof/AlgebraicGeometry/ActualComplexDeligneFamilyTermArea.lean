import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermPack

/-! Identifying the vertical curvature in a regular product chart. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

namespace FamilyTerm

variable {y : Model d} {T : System F (P.curve j y)} {R : P.Pairs}
    {hy : y ∈ (P j).coordinates.domain} {he : e = d + 1} {hY : chartAtlas Y} {hZ : chartAtlas Z}
    [Smooth (P.curve j y).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} {m : Hermitian.Metric (line V 0)}
local notation "U" => familyCover T R hy he hY hZ
local notation "L" l => Patch.sheet (T.patch l) R hy he hY hZ

theorem read_area {A : Relative.Curvature (U)} (ha : T.Framed R hy he hY hZ m A)
    {i : Index Z} {l : Fin T.size} {z : ℂ} {δ : ℂ → ℂ} {f : Total → Model e}
    (hf : AnalyticAt ℂ f (y, z)) (hi : f (y, z) ∈ (Q i).coordinates.domain)
    (hδ : AnalyticAt ℂ δ z) (ht : δ z ∈ closedBall (0 : ℂ) (T.disk l).r)
    (h : ∀ᶠ w in 𝓝 z,
      Nonempty (Q.curve i (f (y, w)) ⟶ Q.curve (T.patch l).i ((L l) (y, δ w)))) :
    readMetric m i f (y, z) (ver _ 1) (ver _ Complex.I) =
      |(fderiv ℝ δ z).det| * A.vertical y l (δ z) := by
  obtain ⟨hg, hh⟩ := (T.patch l).sheet_near R hy he hY hZ ht
  rw [read_slice_change m hf hg hδ hi hh.self_of_nhds.1 h,
    ← ha.reading T R hy he hY hZ m l _ ht, hδ.differentiableAt.fderiv_restrictScalars ℝ]
  let M := LinearMap.inr ℝ (Model d) ℂ
  let φ := (A.form l (y, δ z)).toAlternatingMap.compLinearMap M
  have hv (u v : ℂ) : φ ![u, v] =
      coefficients (A.form l) (ver _ u) (ver _ v) (y, δ z) := by
    change A.form l _ (M ∘ ![u, v]) = A.form l _ ![ver _ u, ver _ v]
    congr 1
    funext i
    fin_cases i <;> rfl
  have heq := Density.area φ (fderiv ℂ δ z)
  rw [hv, hv] at heq
  exact heq

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
