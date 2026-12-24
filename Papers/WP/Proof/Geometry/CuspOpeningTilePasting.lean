import Papers.WP.Proof.Geometry.ActualWeakGradient.LocallyLipschitz
import Papers.WP.Proof.Geometry.ActualCuspCutoff.ClosedFaceLipschitz

/-! Matching classical opening tiles really gives a single weakly
differentiable lift on the original upper plane. Compact tests only
see finitely many closed tiles, even at tangential seam crossings. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace WP.V5.CuspOpening
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs

/-- The pasted value on the actual covered open plane, defined using
a covering tile. Exact seam agreement makes the choice immaterial. -/
def openingPastedLift {I : Type*} (tile : I → Set Plane) (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i) (p : Plane) : ℝ := by
  classical
  exact if hp : p ∈ upperPlane then f (hCover p hp).choose p else 0

theorem opening_pasted_lift_on_tile {I : Type*} (tile : I → Set Plane) (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    {p : Plane} (hp : p ∈ upperPlane) {i : I} (hi : p ∈ tile i) :
    openingPastedLift tile f hCover p = f i p := by
  unfold openingPastedLift
  rw [dite_eq_left hp]
  exact hAgree p hp _ i (hCover p hp).choose_spec hi

private theorem lipschitzOn_paste_on_convex_compact {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (K : Set Plane) (hK : K ⊆ upperPlane) (hConv : Convex ℝ K)
    (S : Finset I) (hS : ∀ p ∈ K, ∃ i ∈ S, p ∈ tile i)
    (hClosed : ∀ i ∈ S, IsClosed (K ∩ tile i))
    (M : NNReal) (hLip : ∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i)) :
    LipschitzOnWith M (openingPastedLift tile f hCover) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let γ (s : ℝ) := (1-s) • x + s • y
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hγK (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : γ s ∈ K :=
    hConv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hDist (s t : ℝ) : dist (γ s) (γ t) = dist x y * |s-t| := by
    have h : γ s - γ t = (s-t) • (y-x) := by dsimp [γ]; module
    rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,dist_comm x y,dist_eq_norm,mul_comm]
  let F := openingPastedLift tile f hCover
  let A (i : I) := γ ⁻¹' (K ∩ tile i) ∩ Icc (0:ℝ) 1
  let M' : NNReal := M*(dist x y).toNNReal
  have hA (i : I) (hi : i ∈ S) : IsClosed (A i) :=
    ((hClosed i hi).preimage hγ).inter isClosed_Icc
  have hCoverA : Icc (0:ℝ) 1 ⊆ ⋃ i ∈ S, A i := by
    intro s hs
    obtain ⟨i,hsi,hi⟩ := hS (γ s) (hγK s hs)
    exact mem_iUnion₂.mpr ⟨i,hsi,⟨⟨hγK s hs,hi⟩,hs⟩⟩
  have hBound (i : I) (hi : i ∈ S) : LipschitzOnWith M' (F ∘ γ) (A i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (openingPastedLift tile f hCover (γ s))
      (openingPastedLift tile f hCover (γ t)) ≤ _
    rw [opening_pasted_lift_on_tile tile f hCover hAgree (hK hs.1.1) hs.1.2,
      opening_pasted_lift_on_tile tile f hCover hAgree (hK ht.1.1) ht.1.2]
    have h := (hLip i hi).dist_le_mul (x:=γ s) hs.1 (y:=γ t) ht.1
    rw [hDist] at h
    simpa only [M',NNReal.coe_mul,Real.coe_toNNReal _ dist_nonneg,mul_assoc,Real.dist_eq] using h
  have h := dist_le_of_finite_closed_interval_cover A (F ∘ γ) M' S hA hBound
    0 1 zero_le_one hCoverA
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  simpa only [Function.comp_apply,h0,h1,sub_zero,mul_one,M',NNReal.coe_mul,
    Real.coe_toNNReal _ dist_nonneg,F] using h

private theorem opening_pasted_lift_lipschitz_near_compact {I : Type*}
    (tile : I → Set Plane) (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
        (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i)))
    (Q : Set Plane) (hQ : IsCompact Q) (hU : Q ⊆ upperPlane) :
    ∃ (V : Set Plane) (M : NNReal), IsOpen V ∧ Q ⊆ V ∧ V ⊆ upperPlane ∧
      LipschitzOnWith M (openingPastedLift tile f hCover) V := by
  by_cases he : Q.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn he continuous_snd.continuousOn
    obtain ⟨B,hB⟩ := hQ.bddAbove_image continuous_norm.continuousOn
    let a := p.2/2
    have hp' : 0 < p.2 := hU hp
    have ha : 0 < a := half_pos hp'
    let K := closedBall (0:Plane) (B+1) ∩ {q | a ≤ q.2}
    let V := ball (0:Plane) (B+1) ∩ {q | a < q.2}
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
    have hConv : Convex ℝ K := (convex_closedBall _ _).inter
      (convex_halfSpace_ge (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear a)
    have hKU : K ⊆ upperPlane := fun q hq => ha.trans_le hq.2
    have hV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
    have hVK : V ⊆ K := fun q hq => ⟨ball_subset_closedBall hq.1,le_of_lt (show a < q.2 from hq.2)⟩
    have hQV : Q ⊆ V := by
      intro q hq
      have h := hB ⟨q,hq,rfl⟩
      refine ⟨?_,(half_lt_self hp').trans_le (hmin hq)⟩
      simpa only [mem_ball,dist_zero_right] using h.trans_lt (lt_add_one B)
    obtain ⟨S,M,hS,hClosed,hLip⟩ := hLocal K hK hConv hKU
    have hPaste := lipschitzOn_paste_on_convex_compact tile f hCover hAgree
      K hKU hConv S hS hClosed M hLip
    exact ⟨V,M,hV,hQV,hVK.trans hKU,hPaste.mono hVK⟩
  · exact ⟨∅,0,isOpen_empty,(not_nonempty_iff_eq_empty.mp he).le,
      empty_subset _,LipschitzOnWith.of_dist_le_mul (by simp)⟩

/-- Exact pasted values are locally Lipschitz in the genuine plane
coordinates, including at shared tile edges. -/
theorem locallyLipschitzOn_opening_pasted_lift {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
        (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i))) :
    LocallyLipschitzOn upperPlane (openingPastedLift tile f hCover) := by
  intro p hp
  obtain ⟨V,M,hV,hpV,_,hLip⟩ :=
    opening_pasted_lift_lipschitz_near_compact tile f hCover hAgree hLocal
      {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  exact ⟨M,V,nhdsWithin_le_nhds (hV.mem_nhds (hpV (mem_singleton p))),hLip⟩

/-- Weak derivatives of the literal glued lift on the actual open chart.
The compact-face premise is ordinary locally finite Lipschitz control. -/
theorem opening_pasted_lift_weak_gradient {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
        (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i))) :
    let F := openingPastedLift tile f hCover
    WeakGradientOn upperPlane (fun p => (F p:ℂ))
      (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) := by
  exact weakGradientOn_of_locallyLipschitzOn (isOpen_lt continuous_const continuous_snd)
    (locallyLipschitzOn_opening_pasted_lift tile f hCover hAgree hLocal)

/-- The same compact patch proof gives continuity of the exact glued
values wherever a physical tile is defined. -/
theorem continuousOn_opening_pasted_lift {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
        (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i))) :
    ContinuousOn (openingPastedLift tile f hCover) upperPlane :=
  (locallyLipschitzOn_opening_pasted_lift tile f hCover hAgree hLocal).continuousOn

/-- Rademacher on the countable open cover of the pasted lift.
This keeps the line-derivative energy calculation independent of a
general weak change-of-coordinates theorem. -/
theorem opening_pasted_lift_ae_differentiableAt {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    (hLocal : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset I) (M : NNReal), (∀ p ∈ K, ∃ i ∈ S, p ∈ tile i) ∧
        (∀ i ∈ S, IsClosed (K ∩ tile i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (f i) (K ∩ tile i))) :
    ∀ᵐ p ∂volume, p ∈ upperPlane → DifferentiableAt ℝ (openingPastedLift tile f hCover) p :=
  ae_differentiableAt_of_locallyLipschitzOn_open (isOpen_lt continuous_const continuous_snd)
    (locallyLipschitzOn_opening_pasted_lift tile f hCover hAgree hLocal)

/-- On a tile interior the two true line derivatives agree with that
tile's derivatives, without claiming differentiability on a seam. -/
theorem opening_pasted_lift_lineDeriv_on_interior {I : Type*} (tile : I → Set Plane)
    (f : I → Plane → ℝ)
    (hCover : ∀ p ∈ upperPlane, ∃ i, p ∈ tile i)
    (hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
    {p : Plane} (hp : p ∈ upperPlane) {i : I} (hi : p ∈ interior (tile i)) (v : Plane) :
    lineDeriv ℝ (openingPastedLift tile f hCover) p v = lineDeriv ℝ (f i) p v := by
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  apply Filter.EventuallyEq.lineDeriv_eq
  filter_upwards [(hU.inter isOpen_interior).mem_nhds (show p ∈ upperPlane ∩ interior (tile i) from ⟨hp,hi⟩)]
    with q hq
  exact opening_pasted_lift_on_tile tile f hCover hAgree hq.1 (interior_subset hq.2)

end WP.V5.CuspOpening
