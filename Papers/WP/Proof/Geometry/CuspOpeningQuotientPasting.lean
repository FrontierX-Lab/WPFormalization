import Papers.WP.Proof.Geometry.CuspOpeningTilePasting
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialLocalWeak

/-! The opened tile functions descend through the actual Fuchsian
action. This keeps the old transported function and the new wedge on the
same target quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2,ℝ))
variable {I : Type*} (tile : I → Set Plane) (f : I → Plane → ℝ)
variable (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
variable (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
variable (hMove : ∀ (γ : Γ) (i : I), ∃ j, ∀ z : ℍ, (z.re,z.im) ∈ tile i →
  ((γ • z).re,(γ • z).im) ∈ tile j ∧ f j ((γ • z).re,(γ • z).im) = f i (z.re,z.im))

include hAgree hMove in
theorem opening_pasted_lift_deck_invariant (γ : Γ) (z : ℍ) :
    openingPastedLift tile f hCover ((γ • z).re,(γ • z).im) =
      openingPastedLift tile f hCover (z.re,z.im) := by
  obtain ⟨i,hi⟩ := hCover (z.re,z.im) z.im_pos
  obtain ⟨j,hj⟩ := hMove γ i
  obtain ⟨hz,heq⟩ := hj z hi
  rw [opening_pasted_lift_on_tile tile f hCover hAgree (γ • z).im_pos hz,
    opening_pasted_lift_on_tile tile f hCover hAgree z.im_pos hi]
  exact heq

/-- The literal opening cutoff obtained from its prescribed tile values. -/
def openingPastedQuotient : OrbitSurface Γ → ℝ :=
  OrbitSurface.descend Γ (fun z => openingPastedLift tile f hCover (z.re,z.im))
    (opening_pasted_lift_deck_invariant Γ tile f hCover hAgree hMove)

theorem opening_pasted_quotient_projection (z : ℍ) :
    openingPastedQuotient Γ tile f hCover hAgree hMove (OrbitSurface.projection Γ z) =
      openingPastedLift tile f hCover (z.re,z.im) := rfl

theorem opening_pasted_quotient_on_tile (z : ℍ) {i : I} (hi : (z.re,z.im) ∈ tile i) :
    openingPastedQuotient Γ tile f hCover hAgree hMove (OrbitSurface.projection Γ z) =
      f i (z.re,z.im) :=
  opening_pasted_lift_on_tile tile f hCover hAgree z.im_pos hi

variable (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
  ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
    (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
    (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i)))

include hLocal in
/-- The actual quotient topology sees the continuous glued cutoff. -/
theorem continuous_opening_pasted_quotient :
    Continuous (openingPastedQuotient Γ tile f hCover hAgree hMove) := by
  apply OrbitSurface.continuous_descend
  exact (continuousOn_opening_pasted_lift tile f hCover hAgree hLocal).comp_continuous
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) (fun z => z.im_pos)

theorem opening_pasted_quotient_range
    (hRange : ∀ p ∈ upperPlane, ∀ i, p ∈ tile i → f i p ∈ Icc (0:ℝ) 1) :
    ∀ q, openingPastedQuotient Γ tile f hCover hAgree hMove q ∈ Icc (0:ℝ) 1 := by
  intro q
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨i,hi⟩ := hCover (z.re,z.im) z.im_pos
  rw [opening_pasted_quotient_on_tile Γ tile f hCover hAgree hMove z hi]
  exact hRange (z.re,z.im) z.im_pos i hi

/-- A physical open neighborhood of the boundary retains the original
cutoff plateau once its actual tile values are one there. -/
theorem opening_pasted_quotient_eq_one_on_projected
    {U : Set ℍ} (hOne : ∀ z ∈ U, ∀ i, (z.re,z.im) ∈ tile i → f i (z.re,z.im) = 1) :
    EqOn (openingPastedQuotient Γ tile f hCover hAgree hMove) 1
      (OrbitSurface.projection Γ '' U) := by
  rintro q ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := hCover (z.re,z.im) z.im_pos
  rw [opening_pasted_quotient_on_tile Γ tile f hCover hAgree hMove z hi]
  exact hOne z hz i hi

include hLocal in
/-- The same actual glued cutoff has an upper-plane distributional
gradient, obtained before making any energy estimate. -/
theorem opening_pasted_quotient_weak_gradient :
    let F := openingPastedLift tile f hCover
    let φ := openingPastedQuotient Γ tile f hCover hAgree hMove
    IsWeakGradient Γ (fun q => (φ q : ℂ))
      (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) := by
  dsimp only [IsWeakGradient]
  apply weakGradientOn_congr_function (isOpen_lt continuous_const continuous_snd).measurableSet
    ?_ (opening_pasted_lift_weak_gradient tile f hCover hAgree hLocal)
  intro p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  change (openingPastedLift tile f hCover (z.re,z.im) : ℂ) =
    planeLift Γ (fun q => (openingPastedQuotient Γ tile f hCover hAgree hMove q : ℂ)) (z.re,z.im)
  rw [actual_planeLift_projection,opening_pasted_quotient_projection]

end WP.V5.CuspOpening
