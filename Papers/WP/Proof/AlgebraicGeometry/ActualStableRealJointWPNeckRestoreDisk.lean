import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadSet

/-! A lift on an entire old compact disk avoiding every translate of the new short waist. -/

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


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B
local notation "D" => retainedCurve h (C₁)

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

theorem oldChart_deck (d : Deck (actualWPReference g n h).val) (z : ℍ) :
    oldChart h f (τ.val.hom d • z) = oldChart h f z := by
  rw [← lift_smul τ d z]
  exact congrArg f.choose.symm (congrArg (oldPoint (Δ τ))
    (OrbitSurface.projection_smul (Δ τ) (lift τ d) z))

theorem restore_disk {r : ℝ} (hr : r ∈ Ioo 0 1)
    (ho : ∀ z ∈ readSet r, oldChart h f z ≠ omittedMark h B) :
    ∃ W : ℍ → ℍ, ∀ z ∈ readSet r,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z ∧
      oldChart h₁ e (W z) = restorePoint h B (oldChart h f z) := by
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (radialHalf r) :=
    fun z => radialHalf_smooth ((radialHalf_inside hr z).trans hr.2)
  obtain ⟨W,hW,he⟩ := restore_lift h B e f (radialHalf r) hc
    (fun z => ho _ ((radialHalf_range hr) ▸ mem_range_self z))
  refine ⟨W ∘ radialHalf r⁻¹,fun z hz => ?_⟩
  obtain ⟨hv,hv'⟩ := radialHalf_inverse hr hz
  exact ⟨(hW _).comp z hv,by rw [Function.comp_apply,he,hv']⟩

theorem lift_compact_away (t : Fin n) {K : Set ℍ} (hK : IsCompact K) :
    ∃ r ∈ Ioo (0:ℝ) 1, K ⊆ readSet r ∧
      ∃ U ∈ 𝓝 (marked (C := C) h t), ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : Lift h C) [Smooth L.source.prestable.projection],
      omittedMark h L ∈ U → ∀ (s : Raw) (v : UniformizedBy h₁ L.source s) (a b : β),
      pslConjugateOrInverse ((P₁).generator 0) a → pslConjugateOrInverse ((P₁).generator t.succ) b →
      ∃ W : ℍ → ℍ, ∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z ∧
        oldChart h₁ v (W z) = restorePoint h L (oldChart h f z) ∧
        ∀ d : β, ε ≤ dist (s.val.hom d • W z) (s.val.hom (b*a) • s.val.hom d • W z) := by
  obtain ⟨r,hr,hs⟩ := readSet_exhausts hK
  obtain ⟨M,hM,hR⟩ := readSet_compact hr
  let U := (oldChart h f '' M)ᶜ
  have hu : U ∈ 𝓝 (marked h t) := by
    have hc := (hM.image (oldChart_smooth h f).continuous).isClosed
    refine hc.isOpen_compl.mem_nhds ?_
    rintro ⟨w,_,hw⟩
    exact oldChart_regular h f w t hw
  obtain ⟨ε,hε,he⟩ := short_local h C t U hu
  refine ⟨r,hr,hs,U,hu,ε,hε,fun L _ hL s v a b ha hb => ?_⟩
  obtain ⟨W,hW⟩ := restore_disk h L v f hr (fun z hz hz' => hL ⟨z,hR hz,hz'⟩)
  refine ⟨W,fun z hz => ⟨(hW z hz).1,(hW z hz).2,fun d => ?_⟩⟩
  by_contra! hd
  have hz' := he L s v a b ha hb _ hd
  change forgetPoint h L (oldChart h₁ v (s.val.hom d • W z)) ∈ U at hz'
  rw [oldChart_deck,(hW z hz).2,forget_restore] at hz'
  exact hz' ⟨z,hR hz,rfl⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
