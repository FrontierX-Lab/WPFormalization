import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseNeighborhood
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChart

/-! Return to a single sheet in a genuine marked fibre through the uniformizing map. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {y : RealModel (WP.dimension g n)}
    {r : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) y)).prestable.projection]
    (e : UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) y)) r)
local notation "Γ₀" => linearGroup (BorderedWP.markedImage r)

theorem hyperbolic_sparse [IsClosedImmersion (v₀ y)] {d δ : ℝ} (hd : 0 < d)
    (a : ℂ → Point X₀) (hf : ∀ w, a w ≫ pr = v₀ y)
    (hi : Set.InjOn a (closedBall (0 : ℂ) d))
    (p : Point X₀) (x : V₀)
    (ho : ∀ w ∈ closedBall (0 : ℂ) d,
        Brody.Plot a w ∧ ∀ k, p ≠ v₀ x ≫ (σ₀) k → a w ≠ v₀ y ≫ (σ₀) k)
    (g₀ : Γ₀) (hg : 2 < |Matrix.trace g₀.val.val|)
    {z : ℍ} (hw : g₀.val • z ∈ ball z δ)
    (ha : ∀ t ∈ ball z δ, plane h i e t ∈ a '' closedBall (0 : ℂ) d) : False := by
  let _ := (domains h i).affine
  let K := e.choose
  let G : ℂ → Surface h (Y₀ y) := fun b =>
    ⟨pullback.lift (a b) (𝟙 k₀) (by rw [hf,Category.id_comp]),pullback.lift_snd _ _ _⟩
  let j := pullback.fst (pr) (v₀ y)
  have hG (b : ℂ) : (G b).point ≫ j = a b := pullback.lift_fst _ _ _
  have hc (b : ℂ) (hb : b ∈ closedBall (0 : ℂ) d) : ContinuousAt (K ∘ G) b :=
    K.continuous.continuousAt.comp
      (plot_smooth h _ G ((ho b hb).1.fibre (pr) (v₀ y) hf)).continuousAt
  have hj : InjOn (K ∘ G) (closedBall (0 : ℂ) d) := by
    intro b hb c hc eq
    apply hi hb hc
    rw [← hG,← hG,K.injective eq]
  have hk (b : ℂ) (hb : b ∈ closedBall (0 : ℂ) d)
      (hn : K (G b) ∉ range (oldPoint Γ₀)) :
      ∃ k, K (G b) = markedCentre r k ∧ p = v₀ x ≫ (σ₀) k := by
    have ht : ¬ ∀ k, K (G b) ≠ markedCentre r k := mt (ordinary_iff r).mpr hn
    push Not at ht
    obtain ⟨k,eq⟩ := ht
    refine ⟨k,eq,?_⟩
    by_contra hne
    have h' : G b = marked h k := K.injective (eq.trans (e.choose_spec k).symm)
    apply (ho b hb).2 k hne
    rw [← hG,h']
    exact pullback.lift_fst _ _ _
  refine no_hyperbolic_disk Γ₀ g₀ hg hd (K ∘ G) hc hj ?_ hw ?_
  · intro b hb c hc hn hn'
    obtain ⟨k,hk₀,hk₁⟩ := hk b hb hn
    obtain ⟨l,hl₀,hl₁⟩ := hk c hc hn'
    have hkl : k = l := by
      by_contra hne
      have h₀ := congrArg (fun f : Point X₀ => f o) (hk₁.symm.trans hl₁)
      exact (Set.disjoint_left.mp ((base).prestable.disjoint hne)) (Set.mem_range_self _)
        ⟨(v₀ x) o,h₀.symm⟩
    exact hk₀.trans (hkl.symm ▸ hl₀.symm)
  intro t ht
  obtain ⟨b,hb,he⟩ := ha t ht
  refine ⟨b,hb,K.eq_symm_apply.mp (Surface.ext ((cancel_mono j).mp ?_))⟩
  exact (hG b).trans he

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
