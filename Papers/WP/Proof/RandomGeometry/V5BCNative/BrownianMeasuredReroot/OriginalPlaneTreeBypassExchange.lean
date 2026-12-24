import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassRay

/-! The reverse cost inequality needs estimates at just two prescribed heights. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m K R G H Q b : ℕ} {D : ℤ}

def TightAt (c : FiniteLabelledContour V n) (h b : ℕ) : Prop :=
  ∀ γ η : ℕ → Option V, γ 0 = origin c → η 0 = origin c →
    (∀ i < h, c.contour.Down (γ i) (γ (i + 1))) →
    (∀ i < h, c.contour.Down (η i) (η (i + 1))) →
    c.contour.successorGraph.dist (γ h) (η h) ≤ b

def ReverseGrowth (a : FiniteLabelledContour V n) (H Q B : ℕ) : Prop :=
  ∀ (m : ℕ) (γ : ℕ → Option V), γ 0 = origin a → γ m = none →
    (∀ k < m, a.contour.Down (γ k) (γ (k + 1))) →
    H ≤ m ∧ Growth a (γ (m - H)) (γ (m - Q)) (2 * (H - Q)) B

theorem reverse_original (hm : 0 < m) (q t : PlaneLabelledTree m) (hw : Swaps hm q t)
    (ha : Ascent K R D (wallPattern K R (G + 2)) 0 (originalPlaneSpatialTree t))
    (hR : 2 ≤ R) (hG : 0 < G) (hd : 3 * band K R ≤ D)
    (hh : H ≤ band K R) (hu : 2 * H ≤ G * (R / 2)) (hq : K * R ≤ Q) (hq' : Q ≤ H)
    (h₁ : TightAt (originalPlaneLabelledTreeContour hm t) H b)
    (h₂ : TightAt (originalPlaneLabelledTreeContour hm t) Q b) :
    ReverseGrowth (originalPlaneLabelledTreeContour hm q) H Q (4 * b) := by
  let a := originalPlaneLabelledTreeContour hm q
  let c := originalPlaneLabelledTreeContour hm t
  have h₀ : z c (start c) = 0 := (z_eq c (start c)).symm.trans
    (((tracks_contour hm t).region 0).first)
  have hm' : c.contour.minimum ≤ -D := (minimum_le_floor hm t).trans ha.hits
  obtain ⟨η, he, hen, hf⟩ := record_ray h₀ (H := H) (by omega)
  obtain ⟨i, hi, hz, hi'⟩ := hf H le_rfl
  obtain ⟨j, hj, hz', hj'⟩ := hf Q hq'
  have hg : Growth c (η H) (η Q) (2 * (H - Q)) 0 := by
    rw [hi', hj']
    exact record_original hm t ha hR hG hd hh hu hq hq' i j hi hj hz hz'
  obtain ⟨e, φ, hw, hx, hy⟩ := hw
  intro k γ hγ hk hn
  have hγ' : φ (γ 0) = none := by rw [hγ, hx]
  have hk' : H ≤ k := by
    have hdist := (descending_isometry a γ k hn).1
    rw [← hw.2.2.2, hγ', hk, hy] at hdist
    have hl : c.contour.pointedLabel (origin c) = 0 := (z_eq c (start c)).trans h₀
    have hp := pointed_dist c.contour (origin c)
    rw [hl] at hp
    change c.contour.successorGraph.dist (origin c) none = k at hdist
    omega
  let δ (i : ℕ) := φ (γ (k - i))
  have hδ : δ 0 = origin c := by unfold δ; rw [Nat.sub_zero, hk, hy]
  have hs := hw.reverse_down γ hγ' hn
  have h₃ := h₁ δ η hδ he (fun _ ht => hs _ (ht.trans_le hk')) hen
  have h₄ := h₂ δ η hδ he (fun _ ht => hs _ (ht.trans_le (hq'.trans hk')))
    (fun _ ht => hen _ (ht.trans_le hq'))
  refine ⟨hk', ?_⟩
  have ht := hg.transfer hw hx hy (originalPlaneSpatialContour_duration q)
    (originalPlaneLabelledTree_vertex_card hm q) (originalPlaneSpatialContour_duration t)
    (originalPlaneLabelledTree_vertex_card hm t) (x := γ (k - H)) (y := γ (k - Q)) h₃ h₄
  rwa [zero_add] at ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
