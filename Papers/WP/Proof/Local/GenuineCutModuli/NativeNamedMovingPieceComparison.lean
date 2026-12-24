import Papers.WP.Proof.Local.GenuineCutModuli.NativeNamedMovingAngularProjection
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNamedMovingCuffPhase
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMovingChamberPhaseAdjustment

/-! The exact based angular comparison can match any prescribed phase
on the original named physical lifts, in both actual arclengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.BoundaryRelabelProposal

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
  (F' : Finset (Classes.Primitive Λ)) (z' : ℍ) (hz' : z' ∈ cutOpen Λ F')
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ e ∈ F', c ≠ e → Disjoint (Classes.trace Λ c) (Classes.trace Λ e))


local notation "D" => pieceGroup Δ F z
local notation "D'" => pieceGroup Λ F' z'
local notation "C" => pieceDomain Δ F z
local notation "C'" => pieceDomain Λ F' z'
local notation "π'" => OrbitSurface.projection D'

/-- Given the exact original based angular comparison, prescribe the
literal real phase on every named side and retain the ambient germ. -/
theorem exists_native_named_moving_piece_comparison
    (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (hImage : G '' C = C')
    (hDeck : ∀ (a : D) x, G (a • x) = E a • G x)
    {J : Type*} (i : J → BoundaryCutLift Δ F z) (j : J → BoundaryCutLift Λ F' z')
    (hInj : Function.Injective fun k => boundaryCutLiftComponent Λ F' z' (j k))
    (u : J → ℝ → C) (v : J → ℝ → C') (hu : ∀ k, Isometry (u k))
    (hv : ∀ k, Isometry (v k))
    (hU : ∀ k, range (u k) = range (namedPantsPhysicalAxis Δ F z (i k)))
    (hV : ∀ k, range (v k) = range (namedPantsPhysicalAxis Λ F' z' (j k)))
    (Ls Lt slope phase τ : J → ℝ) (hsL : ∀ k, 0 < Ls k) (htL : ∀ k, 0 < Lt k)
    (hSlope : ∀ k, slope k ≠ 0)
    (hModel : ∀ k t,
      π' (G (retainedPantsPhysicalAxis Δ F z hz hs hd
        (boundaryCutLiftComponent Δ F z (i k)) t).val) =
      π' (retainedPantsPhysicalAxis Λ F' z' hz' hs' hd'
        (boundaryCutLiftComponent Λ F' z' (j k)) (slope k * t + phase k)).val)
    (A : J → SL(2, ℝ))
    (hStep : ∀ k t, G (u k (t + Ls k)).val = A k • G (u k t).val)
    (hTarget : ∀ k t, A k • (v k t).val = (v k (t + Lt k)).val) :
    ∃ H : C ≃ₜ C',
      (∀ (a : D) (x : C),
        (H ⟨a • x.val,pieceDomain_invariant Δ F z a _ x.property⟩).val = E a • (H x).val) ∧
      (∀ k t, H (u k t) = v k ((Lt k / Ls k) * t + τ k)) ∧
      ∃ x ∈ interior C, ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C, (H ⟨y,hy⟩).val = G y := by
  have hPhase (k : J) : ∃ b : ℝ, ∀ t, G (u k t).val = (v k ((Lt k / Ls k) * t + b)).val := by
    let α (t : ℝ) := (u k t).val
    let β (t : ℝ) := (v k t).val
    have hα : Isometry α := hu k
    have hβ : Isometry β := hv k
    have hαR : range α = range (fun t => (namedPantsPhysicalAxis Δ F z (i k) t).val) := by
      change range (Subtype.val ∘ u k) = range (Subtype.val ∘ namedPantsPhysicalAxis Δ F z (i k))
      rw [range_comp,range_comp,hU k]
    have hβR : range β = range (fun t => (namedPantsPhysicalAxis Λ F' z' (j k) t).val) := by
      change range (Subtype.val ∘ v k) = range (Subtype.val ∘ namedPantsPhysicalAxis Λ F' z' (j k))
      rw [range_comp,range_comp,hV k]
    obtain ⟨a,b,ha,hAffine⟩ := native_named_moving_angular_projection Δ Λ F z hz hs hd
      F' z' hz' hs' hd' (i k) (j k) G E hDeck α β hα hβ hαR hβR
      (slope k) (phase k) (hSlope k) (hModel k)
    have hAx : 2 < |Matrix.trace (A k).val| :=
      Axial.AxisClassification.hyperbolic_of_positive_axis (A k) β hβ (Lt k) (htL k) (hTarget k)
    exact exists_original_named_moving_cuff_phase D' α β hα hβ G (A k) hAx
      (Ls k) (Lt k) (hsL k) (htL k) 1 a b one_ne_zero ha hAffine
      (by simpa only [one_mul] using hStep k) (by simpa only [one_mul] using hTarget k)
  choose b hb using hPhase
  exact exists_original_moving_chamber_prescribed_phases Δ F z Λ F' z' hz' hs' hd'
    G E hImage hDeck j hInj u v hv hV (fun k => Lt k / Ls k) b τ hb

end WP.V5.Local.MarkedReference
