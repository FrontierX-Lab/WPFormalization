import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortSlot

/-! A tracked subtree whose repeated sites coincide has the required window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem window_original {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
    (ht : Tracks C A (sites (originalPlaneSpatialTree q) shift))
    (hr : Reads C A (sites (originalPlaneSpatialTree q) shift)) :
    Window C A shift (originalPlaneLabelledTreeContour hm q) := by
  let t := originalPlaneSpatialTree q
  let d := (originalPlaneSpatialContour t 0).length
  let f := addHeight shift
  have he : sites t shift = (sites t 0).map f := by
    simpa only [zero_add] using sites_add t 0 shift
  change Tracks C A (sites t shift) at ht
  change Reads C A (sites t shift) at hr
  rw [he] at ht hr
  have h₀ (i : ℕ) (hi : i ≤ d) : i < (sites t 0).length := by
    unfold d t at *
    rw [originalPlaneSpatialContour_duration] at hi
    rw [sites_length]
    omega
  have h₁ (i : ℕ) (hi : i ≤ d) : i < ((sites t 0).map f).length := by
    rw [List.length_map]
    exact h₀ i hi
  constructor
  · intro i hi
    have h := (ht i (h₁ i hi)).1
    rw [List.getElem_map, ← corner_site hm q i (h₀ i hi)] at h
    exact h
  intro i hi j hj
  constructor
  · intro hc
    have h := (ht i (h₁ i hi)).2 j (h₁ j hj) hc
    rw [List.getElem_map, List.getElem_map] at h
    have hv := addHeight_inj shift h
    rw [← corner_site hm q i (h₀ i hi), ← corner_site hm q j (h₀ j hj)] at hv
    exact Subtype.ext hv
  intro hc
  apply hr i (h₁ i hi) j (h₁ j hj)
  rw [List.getElem_map, List.getElem_map,
    ← corner_site hm q i (h₀ i hi), ← corner_site hm q j (h₀ j hj), hc]

theorem Window.first (h : Window C A shift c) (hf : Flux.first c i) :
    Landing C A (z c i + shift) (A + i.val) := by
  refine ⟨Nat.le_add_right _ _, h.label i, ?_⟩
  intro k hk hk'
  let j : Fin n := ⟨k - A, by omega⟩
  have hv : j < i := by change k - A < i.val; omega
  have hj : A + j.val = k := Nat.add_sub_of_le hk
  have he := h.label j
  rw [hj] at he
  have := hf j hv
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
