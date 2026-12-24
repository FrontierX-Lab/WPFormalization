import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldLogUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteWaist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckForgetLift

/-! The actual old marked coordinate has unit winding around a peripheral pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P₀₀" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i

local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P₀₀ idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀₀ idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀₀ idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "oldV" => RealModel (WP.dimension g n)
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "β" => Deck (Subtype.val R₁)
local notation "o" => IsLocalRing.closedPoint ℂ

open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification

local notation "X₁" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "pr₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "pr₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "old" y:max => m₀ (c₁ y)

local notation "W" => Model (WP.dimension g n)
local notation "E" => W × ℂ
local notation "Germ" => System.FamilyGerm (P := domains h) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve}
    {c : Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

variable {y : RealModel (WP.dimension g (n + 1))}
    (hy : complexify (WP.dimension g (n + 1)) y ∈ (Drop.source h i).coordinates.domain)
    [Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)).prestable.projection]
local notation "Y" => Y₀(old y)
local notation "U" => Y₁(c₁ y)
local notation "p" => o₀(old y)
local notation "j₀" => pullback.fst pr₀ (p)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst pr₁ (o₁(c₁ y))
local notation "T" u:max => Projection.total F i (c₁ y) (Surface.point u ≫ j₁)
local notation "z₀" => Projection.total F i (c₁ y) (o₁(c₁ y) ≫ mk₁ 0)
local notation "z₁" t:max => o₀(old y) ≫ mk₀ t
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (e : UniformizedBy (stable_succ h)
      ((domains (stable_succ h)).curve i (complexify (WP.dimension g (n + 1)) y)) ρ)
local notation "X" w:max => Projection.total F i (c₁ y) (plane h₁ i e w)
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "Xc" u:max => Prod.snd (c (X u))

include hy in
theorem waist_log_degree (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) r, Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (hm : chartIn h i H c r y (z₁ t)) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    {l : ℝ → ℍ} (hl : Continuous l)
    (hw : ∀ s, chartIn h i H c r y (X(l s)))
    {D : ℝ → ℂ} (hD : Continuous D)
    (hL : ∀ s, Complex.exp (D s) = Xc(l s) - (c (z₁ t)).2)
    {u v : ℝ} (he : l v = ρ.val.hom (b * a) • l u)
    {k : ℤ} (hk : D v = D u + (k : ℂ) * Ω) : k = 1 ∨ k = -1 := by
  let _ := Drop.Genus.old_curve_smooth h hy
  let _ : IsClosedImmersion (p) := isClosedImmersion_of_comp_eq_id ((P₀₀).family idx).ground _
    ((P₀₀ idx).coordinates.ground_eq ((F).mapsChart i hy))
  let B := (F).fixed i hy (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth (U).prestable.projection)
  obtain ⟨τ,f⟩ := uniformizes h (Y)
  obtain ⟨L,hc,hp⟩ := forget_lift h B e f
  obtain ⟨d,hd,_,hδ⟩ := Deletion.waist h B e f L hc.continuous hp t a b ha hb
  obtain ⟨G,hG⟩ := waist_disk_surface h i hy (fun w hw => (hH w hw).1)
  have ht : (L ∘ l) v = (d : SL₂) • (L ∘ l) u := by rw [Function.comp_apply,he,hδ]; rfl
  refine waist_log_unit (Δ τ) hm.2.1 (f := f.choose ∘ G)
    (fun w h => f.choose.continuous.continuousAt.comp (hG w h).1) ?_
    (hc.continuous.comp hl) hD hL ?_ hd ht hk
  · intro w h₀ hn
    apply (ordinary_iff τ).mpr
    intro j hj
    have hu : G w = Surface.marked h (C := Y) j :=
      f.choose.injective (hj.trans (f.choose_spec j).symm)
    have hg : H (old y, w) = o₀(old y) ≫ mk₀ j := by
      rw [← (hG w h₀).2,hu]
      exact cartesianMarks_fst _ _ _ (G₀).prestable.section_eq j
    have hj' : j = t := Classical.byContradiction fun hn' => (hH w h₀).2 j hn' hg
    subst j
    have hr : (c (H (old y, w))).2 = w := congrArg Prod.snd (hH w h₀).1.2.1.self_of_nhds
    exact hn (hr.symm.trans (congrArg (fun z => (c z).2) hg))
  intro s
  have hs := ball_subset_closedBall (hw s).2.1
  refine ⟨hs,?_⟩
  have h₀ : H (old y, Xc(l s)) = X(l s) := by
    rw [← (hw s).1,Prod.mk.eta,(hw s).2.2]
  have hx : G (Xc(l s)) = f.choose.symm ((op τ) (L (l s))) := by
    apply Surface.ext
    apply (cancel_mono (j₀)).mp
    rw [(hG _ hs).2,h₀,hp,Category.assoc]
    exact (F).total_fibre i hy _ (e.choose.symm ((op ρ) (l s))).ground
  exact (congrArg f.choose hx).trans (f.choose.apply_symm_apply _)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
