import Papers.WP.Proof.Local.GenuineCutModuli.NativeExactAngularMarking
import Papers.WP.Proof.Local.GenuineCutModuli.NativeNamedMovingPieceComparison

/-! Exact original based words and a common standard pair realize the
phase-adjusted moving homeomorphism on the original closed chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open PhysicalCuspLabels WP.Topology.StandardOrientable
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.BoundaryRelabelProposal

variable (Γ Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (d : ℝ) (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (hd : 0 < d) (hdF : d < fillCut)
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hs : ∀ b ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ b).axis)
    (Ico 0 (Classes.length Δ b)))
  (hh : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → Disjoint (Classes.trace Δ b) (Classes.trace Δ c))
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (F' : Finset (Classes.Primitive Λ)) (z' : ℍ) (hz' : z' ∈ cutOpen Λ F')
  (hs' : ∀ b ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ b).axis)
    (Ico 0 (Classes.length Λ b)))
  (hh' : ∀ b ∈ F', ∀ c ∈ F', b ≠ c → Disjoint (Classes.trace Λ b) (Classes.trace Λ c))
  (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "B" => ConnectedComponents (boundary D C)
local notation "B'" => ConnectedComponents (boundary D' C')
local notation "J" => markedIndex Δ F z
local notation "g" j:max => markedEndDeck Δ F hs hh z hz j
local notation "g'" j:max => markedEndDeck Λ F' hs' hh' z' hz' j
local notation "ell" => physicalPeriod Δ F hs hh z hz
local notation "ell'" => physicalPeriod Λ F' hs' hh' z' hz'

set_option maxHeartbeats 700000 in
-- The two dependent native chamber types require extended elaboration of the transported word.
include hΓ hd hdF in
/-- Both full real arclength frames and their exact deck generators can
be carried to the chosen phases at once, with a positive interior germ. -/
theorem exists_exact_native_moving_frames_of_shared_reference
    {genus ends : ℕ} (P : PairModel (deepParabolicTruncation Γ d) (coreBoundary Γ d) genus ends)
    (Q : PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hh z hz hf) genus ends)
    (Q' : PairModel (finiteCutCompactCore Λ F' z' hz')
      (markedCoreBoundary Λ F' hs' hh' z' hz' hf') genus ends)
    (hValid : 1 ≤ genus ∨ 1 ≤ ends) {I : Type*}
    (i : I → BoundaryCutLift Δ F z) (j : I → BoundaryCutLift Λ F' z')
    (β : B ≃ B') (hβ : ∀ k, β (boundaryCutLiftComponent Δ F z (i k)) =
      boundaryCutLiftComponent Λ F' z' (j k))
    (hInjective : Injective fun k => boundaryCutLiftComponent Λ F' z' (j k))
    (ψ : ParabolicCuspClass D ≃ ParabolicCuspClass D')
    (R : CofiniteSurfaceGroup) (slots : J → Deck R.val)
    (e : Deck R.val ≃* D) (e' : Deck R.val ≃* D')
    (H : ℍ ≃ₜ ℍ) (H' : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H) (hH' : IsotopicToIdentity H')
    (hE : ∀ (a : Deck R.val) y, H ((a : PSL2) • y) = e a • H y)
    (hE' : ∀ (a : Deck R.val) y, H' ((a : PSL2) • y) = e' a • H' y)
    (hWords : ∀ k : J, ∃ a : D,
      e (slots k) = a * (g k) * a⁻¹ ∨ e (slots k) = a * (g k)⁻¹ * a⁻¹)
    (hWords' : ∀ k : J, ∃ a : D',
      e' (slots k) = a * (g' ((Equiv.sumCongr β ψ) k)) * a⁻¹ ∨
        e' (slots k) = a * (g' ((Equiv.sumCongr β ψ) k))⁻¹ * a⁻¹)
    (u : I → ℝ → C) (v : I → ℝ → C') (hu : ∀ k, Isometry (u k))
    (hv : ∀ k, Isometry (v k))
    (hU : ∀ k, range (u k) = range (namedPantsPhysicalAxis Δ F z (i k)))
    (hV : ∀ k, range (v k) = range (namedPantsPhysicalAxis Λ F' z' (j k)))
    (Ls Lt τ : I → ℝ) (hsL : ∀ k, 0 < Ls k) (htL : ∀ k, 0 < Lt k)
    (a : I → Deck R.val) (σ : I → ℤ)
    (hStep : ∀ k t, (e (a k) ^ σ k) • (u k t).val = (u k (t + Ls k)).val)
    (hTarget : ∀ k t, (e' (a k) ^ σ k) • (v k t).val = (v k (t + Lt k)).val) :
    let μ := e.symm.trans e'
    ∃ (T : C ≃ₜ C') (P₀ : ℍ ≃ₜ ℍ), IsotopicToIdentity P₀ ∧
      (∀ (b : D) (x : C),
        (T ⟨b • x.val,pieceDomain_invariant Δ F z b _ x.property⟩).val = μ b • (T x).val) ∧
      (∀ k t, T (u k t) = v k ((Lt k / Ls k) * t + τ k)) ∧
      ∃ x ∈ interior C, ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C, (T ⟨y,hy⟩).val = P₀ y := by
  intro μ
  obtain ⟨f,G,s,hG,hImage,hProj,hDeck,hSign,hAngle⟩ :=
    exists_native_exact_angular_marking_of_shared_reference Γ hΓ d hd hdF
      Δ F hs hh z hz hf Λ F' hs' hh' z' hz' hf'
      P Q Q' hValid β ψ R slots e e' H H' hH hH' hE hE' hWords hWords'
  let b (k : I) := boundaryCutLiftComponent Δ F z (i k)
  let b' (k : I) := boundaryCutLiftComponent Λ F' z' (j k)
  let slope (k : I) := (s (b k) : ℝ) * (ell' (b' k) / ell (b k))
  have hSlope (k : I) : slope k ≠ 0 := by
    have hS : (s (b k) : ℝ) ≠ 0 := by rcases hSign (b k) with h | h <;> simp [h]
    exact mul_ne_zero hS (div_ne_zero (physicalPeriod_pos Λ F' hs' hh' z' hz' (b' k)).ne'
      (physicalPeriod_pos Δ F hs hh z hz (b k)).ne')
  have hModel (k : I) (t : ℝ) :
      OrbitSurface.projection D' (G (retainedPantsPhysicalAxis Δ F z hz hs hh (b k) t).val) =
      OrbitSurface.projection D'
        (retainedPantsPhysicalAxis Λ F' z' hz' hs' hh' (b' k) (slope k * t + 0)).val := by
    have h : β (b k) = b' k := hβ k
    have hAngle' := hAngle (b k)
    rw [h] at hAngle'
    exact native_exact_angular_projection_real Δ F hs hh z hz Λ F' hs' hh' z' hz'
      f G hProj (b k) (b' k) (s (b k)) hAngle' t
  let A (k : I) : SL(2, ℝ) := (e' (a k) ^ σ k : D')
  have hTransfer (k : I) (t : ℝ) : G (u k (t + Ls k)).val = A k • G (u k t).val := by
    rw [← hStep k t,hDeck]
    have hμ : μ (e (a k) ^ σ k) = e' (a k) ^ σ k := by
      rw [map_zpow]
      change e' (e.symm (e (a k))) ^ σ k = _
      rw [e.symm_apply_apply]
    rw [hμ]
    rfl
  obtain ⟨T,hEq,hT,hGerm⟩ := exists_native_named_moving_piece_comparison Δ Λ F z hz hs hh
    F' z' hz' hs' hh' G μ hImage hDeck i j hInjective u v hu hv hU hV Ls Lt slope (fun _ => 0) τ
    hsL htL hSlope hModel A hTransfer hTarget
  exact ⟨T,G,hG,hEq,hT,hGerm⟩

end WP.V5.Local.MarkedReference
