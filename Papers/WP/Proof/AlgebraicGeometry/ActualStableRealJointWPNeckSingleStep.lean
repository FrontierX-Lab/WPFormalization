import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallAxial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingEqual

/-! Recognize a primitive motion in the original reference marking . -/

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

def SinglePairOnly (t : Fin n) (ε : ℝ) (r : Raw) : Prop :=
  ∀ d : β, IsAxial (d : PSL2) → (∀ a : β, ∀ k : ℕ, 2 ≤ k → a ^ k ≠ d) →
    physicalLength (r.val.hom d) < ε →
    ∃ a b : β, pslConjugateOrInverse ((P₁).generator 0) a ∧
      pslConjugateOrInverse ((P₁).generator t.succ) b ∧ pslConjugateOrInverse d (b * a)

theorem split_primitive (t : Fin n) (a b d : β)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (he : pslConjugateOrInverse d (b * a)) :
    ∃ x y : β, pslConjugateOrInverse ((P₁).generator 0) x ∧
      pslConjugateOrInverse ((P₁).generator t.succ) y ∧ d = y * x := by
  have eq := @pslConjugateOrInverse_equivalence (R₁).val
  obtain ⟨g,hg|hg⟩ := eq.symm he
  · exact ⟨g * a * g⁻¹,g * b * g⁻¹,eq.trans ha ⟨g, Or.inl rfl⟩,
      eq.trans hb ⟨g, Or.inl rfl⟩,by rw [hg]; group⟩
  exact ⟨g * a⁻¹ * g⁻¹,(g * a⁻¹) * b⁻¹ * (g * a⁻¹)⁻¹,eq.trans ha ⟨g, Or.inr rfl⟩,
    eq.trans hb ⟨g * a⁻¹, Or.inr rfl⟩,by rw [hg]; group⟩

theorem reference_length (r : Raw) (d : β) (z : ℍ)
    (ha : 2 < |Matrix.trace (lift r d).val.val|) :
    IsAxial (d : PSL2) ∧ 0 < physicalLength (r.val.hom d) ∧
      physicalLength (r.val.hom d) ≤ dist z ((lift r d).val • z) := by
  have he : physicalLength (r.val.hom d) = translationLength (lift r d).val := by
    unfold physicalLength translationLength
    simp only [lift_smul]
  have hp : 0 < physicalLength (r.val.hom d) := he.symm ▸ translationLength_pos _ ha
  refine ⟨?_,hp,he.trans_le (translationLength_le_displacement _ _)⟩
  by_contra hn
  have hne : (d : PSL2) ≠ 1 := by
    intro hd
    apply hp.ne'
    rw [show d = 1 from Subtype.ext hd,map_one]
    simp [physicalLength]
  have hpar := (parabolic_iff_not_axial_of_deck (R₁).val _ d.property hne).mpr hn
  obtain ⟨j,y,k,hk,hh⟩ := ((P₁).complete d).mp hpar
  exact hp.ne' (original_physicalLength_of_parabolic
    ((r.property.cusps d).mpr ⟨j,y,k,rfl,hk,hh⟩))

theorem single_step {r : Raw} {t : Fin n} {ε : ℝ} (hs : SinglePairOnly h t ε r)
    (z : ℍ) (c : Δ r) (hc : 2 < |Matrix.trace c.val.val|)
    (hp : ∀ d : Δ r, ∀ k : ℕ, 2 ≤ k → d ^ k ≠ c) (hd : dist z (c.val • z) < ε) :
    ∃ a b : β, pslConjugateOrInverse ((P₁).generator 0) a ∧
      pslConjugateOrInverse ((P₁).generator t.succ) b ∧ lift r (b * a) = c ∧
      0 < physicalLength (r.val.hom (b * a)) ∧
      physicalLength (r.val.hom (b * a)) ≤ dist z (c.val • z) := by
  obtain ⟨d,rfl⟩ := (lift r).surjective c
  obtain ⟨ha,hL,hz⟩ := reference_length h r d z hc
  have hq (a : β) (k : ℕ) (hk : 2 ≤ k) : a ^ k ≠ d := by
    intro he
    exact hp (lift r a) k hk ((map_pow _ _ _).symm.trans (congrArg _ he))
  obtain ⟨a,b,hh,hb,he⟩ := hs d ha hq (hz.trans_lt hd)
  obtain ⟨x,y,hx,hy,rfl⟩ := split_primitive h t a b d hh hb he
  exact ⟨x,y,hx,hy,rfl,hL,hz⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
