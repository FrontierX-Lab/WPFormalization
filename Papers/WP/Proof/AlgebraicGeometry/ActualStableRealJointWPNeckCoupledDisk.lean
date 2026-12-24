import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPatch

/-! Uniform conformal patches and marked returning words through an arbitrary real pair turn. -/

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

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0

def CoupledDisk (r : ℝ) (σ : Raw) (W V : ℍ → ℍ) : Prop :=
  (∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z ∧
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ V z ∧ oldChart h₁ e (W z) = restorePoint h B (oldChart h f z)) ∧
  ∀ z ∈ readSet r, ∀ w ∈ readSet r, ∀ d : β,
    ρ.val.hom d • W z = W w → σ.val.hom d • V z = V w

theorem coupled_disk (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n) {K : Set ℍ} (hK : IsCompact K) :
    ∃ r ∈ Ioo (0:ℝ) 1, K ⊆ readSet r ∧ ∃ U ∈ 𝓝 (marked (C := C) h t), ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : Lift h C) [Smooth L.source.prestable.projection],
      omittedMark h L ∈ U → ∀ (s : Raw) (v : UniformizedBy h₁ L.source s),
      pairMoment 0 t.succ (toModuli s) < ε →
      ∀ (a : ℝ) (σ : Raw), toMarkedClass σ = pairTurn h₁ 0 t.succ a (toMarkedClass s) →
        ∃ W V : ℍ → ℍ, CoupledDisk h L v f r σ W V := by
  obtain ⟨r,hr,hK',U,hU,δ,hδ,hg⟩ := lift_compact_away h f t hK
  refine ⟨r,hr,hK',U,hU,min (δ^2/2) (turnRadius^2/2),lt_min (by positivity)
    (by have := turnRadius_pos; positivity),fun L _ hL s v hv a σ hσ => ?_⟩
  have hp : (0 : Fin (n + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
  obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h₁ hs hp (toMarkedClass s)
    (lt_min_iff.mp hv).2
  rw [pairTurn_eq h₁ hs F hi _ hl] at hσ
  have he : cuff D i (toMarkedClass s) = physicalLength (s.val.hom (D.axis i).deck) :=
    (Origin.chart_length F (toMarkedClass s) i).symm.trans (F.actualLength s i)
  have hshort : physicalLength (s.val.hom (D.axis i).deck) < δ := by
    have hb := (active_read h₁ hs F hi (toMarkedClass s) hl).1
    rw [BorderedWP.forgetMarking_rep,he] at hb
    nlinarith [(lt_min_iff.mp hv).1]
  obtain ⟨b,hb,hb'⟩ := hi
  obtain ⟨W,hW⟩ := hg L hL s v ((P₁).generator 0) b ⟨1,Or.inl (by simp)⟩ hb
  have ha : ∀ z ∈ W '' readSet r, ∀ d : β, physicalLength (s.val.hom (D.axis i).deck) <
      dist (s.val.hom d • z) (s.val.hom (D.axis i).deck • s.val.hom d • z) := by
    rintro _ ⟨z,hz,rfl⟩ d
    exact hshort.trans_le (by rw [hb']; exact (hW z hz).2.2 d)
  have hc : ContinuousOn W (readSet r) := fun z hz =>
    (hW z hz).1.continuousAt.continuousWithinAt
  have hn : (W '' readSet r).Nonempty := by
    rw [← radialHalf_range hr]
    exact (Set.range_nonempty _).image _
  obtain ⟨k,hk,hk'⟩ := turn_patch F i s σ ((readSet_connected hr).image W hc) hn ha a hσ
  refine ⟨W,fun z => k • W z,fun z hz => ⟨(hW z hz).1,
    (hk _).comp z (hW z hz).1,(hW z hz).2.1⟩,fun z hz w hw d hd => ?_⟩
  have ht := hk' d (W z) (mem_image_of_mem W hz) (hd.symm ▸ mem_image_of_mem W hw)
  rw [ht,mul_smul,inv_smul_smul,mul_smul,hd]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
