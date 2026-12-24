import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckOtherShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShield

/-! A nonzero shield on a reflected surface rules out every short primitive outside the pair. -/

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
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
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

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.WeilPetersson
open Axial Axial.Classification
local notation "β" => Deck (Subtype.val R₁)
local notation "C₀" => RealModel (WP.dimension g (n + 1))
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

open Physical.Weak

theorem shield_forces_single {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (e : MulAut β) (he : ∀ k, IsConj ((P₁).generator k)⁻¹ (e ((P₁).generator k)))
    (r u : Raw) (hh : ∀ d, u.val.hom d = reflectingPSL (r.val.hom (e d)))
    (t : Fin n) (hn : Outside.avoid 0 t.succ (rise s) (toModuli u) ≠ 0) :
    SinglePairOnly h t s r := by
  intro d hd hp hl
  by_contra! hx
  have hpos : 0 < physicalLength (r.val.hom d) :=
    Outside.distance_pos (toMarkedClass r)
      (⟨Outside.project d,d,hd,hp,hx,rfl⟩ : Outside.curves (P₁) 0 t.succ)
  have hf : physicalLength (u.val.hom (e.symm d)) = physicalLength (r.val.hom d) := by
    rw [hh, MulEquiv.apply_symm_apply, mirror_length]
  have ha : IsAxial (e.symm d : PSL2) := by
    by_contra hno
    have hne : (e.symm d : PSL2) ≠ 1 := by
      intro hd'
      apply hpos.ne'
      rw [← hf,show e.symm d = 1 from Subtype.ext hd',map_one]
      simp [physicalLength]
    have hpar := (parabolic_iff_not_axial_of_deck (R₁).val _ (e.symm d).property hne).mpr hno
    obtain ⟨j,y,k,hk,hj⟩ := ((P₁).complete _).mp hpar
    exact hpos.ne' (hf.symm.trans (original_physicalLength_of_parabolic
      ((u.property.cusps _).mpr ⟨j,y,k,rfl,hk,hj⟩)))
  have hm (k) (a : β) (hk : pslConjugateOrInverse ((P₁).generator k) a) :
      pslConjugateOrInverse ((P₁).generator k) (e a) := by
    obtain ⟨w,hw⟩ := isConj_iff.mp (he k)
    exact pslConjugateOrInverse_equivalence.trans ⟨w,Or.inr hw.symm⟩
      (pslConjugateOrInverse_map e hk)
  apply hn
  refine Outside.avoid_zero u (actualWPPants g (n+1) h₁) 0 t.succ hs (by linarith)
    ha ?_ (hf.trans_le hl.le) ?_
  · intro c k hk hpow
    exact hp (e c) k hk (by rw [← map_pow,hpow,MulEquiv.apply_symm_apply])
  intro a b h₁' h₂' hab
  apply hx (e a) (e b) (hm _ _ h₁') (hm _ _ h₂')
  simpa only [map_mul,MulEquiv.apply_symm_apply] using pslConjugateOrInverse_map e hab


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
