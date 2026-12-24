import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkTerminal

/-! The developed marking along the full circle has the prescribed lifted endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y
local notation "T₁" => Fin (WP.dimension g (n + 1))

open Developing WP.V5.Spectral.ActualCuspCountProof
local notation "Ref" => CompleteSurface (Subtype.val (R₁))
local notation "pr₀" => referenceProjection (R₁)
local notation "κ" j:max => referenceCentre (P₁) j

variable (φ : ℂ → Surface hr C) (t : Fin n) (ht : φ 0 = Surface.marked hr t)
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (hm : ∀ w ∈ ball (0 : ℂ) 1, ∀ j, φ w = Surface.marked hr j → w = 0 ∧ j = t)
    (hφ : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w)

include hi hm hφ
set_option maxHeartbeats 650000 in
-- Retain the precise lifted endpoint marking selected by the based curve.
theorem marked_path {y : ℂ} (u v : Raw)
    (E : Ref ≃ₜ M₀) (L : ℍ ≃ₜ ℍ)
    (he : ∀ i, PositiveGerm E (κ i)) (he₀ : E (κ 0) = φ y)
    (hle : ∀ t : Fin n, E (κ t.succ) = Surface.marked hr t)
    (hl : ∀ d : β, ∀ z, L ((d : PSL2) • z) = u.val.hom d • L z)
    (K : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage u))
    (hK : ∀ z, K (E (pr₀ z)) = (op u) (L z))
    (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M₀ ≃ₜ M₀)
    (l : ℍ ≃ₜ ℍ) (hinside : ∀ z, w z ∈ D₀)
    (hcont : Continuous (fun q : ℝ × M₀ => J q.1 q.2)) (hstart : ∀ z, J 0 z = z)
    (hmove : ∀ s, J s (φ y) = φ (w (circleParam s)))
    (hfix : ∀ j s, J s (Surface.marked hr j) = Surface.marked hr j)
    (hj : ∀ z, K.symm ((op u) (l z)) = J 1 (K.symm ((op u) z)))
    (A' : MulAut β) (ha : ∀ d, v.val.hom d = u.val.hom (A' d))
    (hv : ∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) :
    ∃ r : ℝ → Raw, Continuous (BorderedWP.toMarkedClass ∘ r) ∧
      toMarkedClass (r 0) = toMarkedClass u ∧ toMarkedClass (r 1) = toMarkedClass v ∧
      ∀ a, ∃ H : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (r a)),
        H (φ (w (circleParam a))) = markedCentre (r a) 0 ∧
        ∀ k : Fin n, H (Surface.marked hr k) = markedCentre (r a) k.succ := by
  let G (t : ℝ) := E.trans (J t)
  have hg : Continuous fun q : ℝ × Ref => G q.1 q.2 :=
    hcont.comp (continuous_fst.prodMk (E.continuous.comp continuous_snd))
  have hg₀ : G 0 = E := Homeomorph.ext fun x => hstart _
  have hg' (a : ℝ) : G a (κ 0) = φ (w (circleParam a)) := by
    change J a (E _) = _
    rw [he₀,hmove]
  have hk' (k : Fin n) (a : ℝ) : G a (κ k.succ) = Surface.marked hr k := by
    change J a (E _) = _
    rw [hle,hfix]
  have hk (i) (h : i ≠ (0 : Fin (n+1))) :
      (∀ s, G s (κ i) = G 0 (κ i)) ∧ ∀ z ∈ D₀, φ z = G 0 (κ i) → z = 0 := by
    obtain ⟨k,rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left h
    rw [hk']
    exact ⟨hk' k,fun z hz heq => (hm z hz k heq).1⟩
  have hreg : Regularized (P₁) (G 0) := by rw [hg₀]; exact ⟨E,along_self _ _,he⟩
  obtain ⟨r,hc',hr'⟩ := track_continuous (P₁) φ hi hφ G hg (w ∘ circleParam) 0
    (hc.comp continuous_circleParam) (fun _ => ⟨hinside _,hn _⟩) hg' hk
    (actualWPStableFN g (n+1) h₁ 0 (fun _ => le_rfl)) hreg
  refine ⟨r,hc',tracked_unique (P₁) _ _ _ (hr' 0).1 ?_,
    tracked_unique (P₁) _ _ _ (hr' 1).1 ?_,fun a => ?_⟩
  · rw [hg₀]
    exact ⟨K,L,hl,hK⟩
  · refine tracked_terminal hr _ v _ (tracked_reindex hr u v A' ha) K (L.trans l)
      (fun d z => ?_) (fun z => ?_)
    · rw [Homeomorph.trans_apply,Homeomorph.trans_apply,hl,hv]
    change K (J 1 (E (pr₀ z))) = (op u) (l (L z))
    rw [← K.symm_apply_apply (E (pr₀ z)),hK,← hj,K.apply_symm_apply]
  obtain ⟨H,hH⟩ := (hr' a).2
  exact ⟨H,by rw [← hg',hH],fun k => by rw [← hk' k a,hH]⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
