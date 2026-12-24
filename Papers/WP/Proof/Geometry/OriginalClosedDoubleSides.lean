import Papers.WP.Proof.Geometry.ActualFiniteCutEvenBoundaryCollars
import Mathlib.Topology.Piecewise

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric _root_.Topology

namespace WP.Geometry.MetricDouble
variable {X : Type u} [MetricSpace X] (A : Set X) [Nonempty A]
local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe

theorem copies_closed [CompleteSpace X] : IsClosed (range L) ∧ IsClosed (range R) := by
  exact ⟨(Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe).isClosedEmbedding
      |>.isClosed_range,
    (Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe).isClosedEmbedding
      |>.isClosed_range⟩

/-- A genuine point of BOTH exclusive sides in every open neighborhood of the same seam point. -/
theorem seam_open_both_sides (hA : IsClosed A) (hd : Dense (Aᶜ : Set X))
    (O : Set D) (hO : IsOpen O) (b : X) (hb : b ∈ A) (hOb : L b ∈ O) :
    ∃ q : X, q ∉ A ∧ L q ∈ O ∧ R q ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hOb)
  obtain ⟨q, hq, hqb⟩ := hd.exists_dist_lt b hε
  have hL := Metric.toGlueL_isometry (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  have hR := Metric.toGlueR_isometry (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  have he : L b = R b := (left_eq_right_iff A hA b b).mpr ⟨rfl, hb⟩
  refine ⟨q, hq, hball ?_, hball ?_⟩
  · change dist (L q) (L b) < ε
    simpa only [hL.dist_eq, dist_comm] using hqb
  · change dist (R q) (L b) < ε
    simpa only [he, hR.dist_eq, dist_comm] using hqb

/-- Actual seam neighborhoods cannot be confined to either original closed copy. -/
theorem seam_open_not_subset_copies (hA : IsClosed A) (hd : Dense (Aᶜ : Set X))
    (O : Set D) (hO : IsOpen O) (hne : (O ∩ (L '' A)).Nonempty) :
    ¬O ⊆ range L ∧ ¬O ⊆ range R := by
  obtain ⟨x, hxO, b, hb, rfl⟩ := hne
  obtain ⟨q, hq, hLq, hRq⟩ := seam_open_both_sides A hA hd O hO b hb hxO
  constructor
  · intro hsub
    obtain ⟨p, hp⟩ := hsub hRq
    have ht := (left_eq_right_iff A hA p q).mp hp
    exact hq (ht.1 ▸ ht.2)
  · intro hsub
    obtain ⟨p, hp⟩ := hsub hLq
    exact hq ((left_eq_right_iff A hA q p).mp hp.symm).2

/-- An actual open chart's two preconnected signed halves choose OPPOSITE original copies.
The sign may vary from component to component; no orientation is assumed. -/
theorem open_chart_signed_halves [CompleteSpace X] (hA : IsClosed A)
    (hd : Dense (Aᶜ : Set X)) {Y : Type v} [TopologicalSpace Y]
    (e : Y → D) (he : IsOpenEmbedding e) (s : Y → ℝ)
    (hz : ∀ y, e y ∈ L '' A ↔ s y = 0)
    (hp : IsPreconnected {y | 0 < s y}) (hn : IsPreconnected {y | s y < 0})
    (y₀ : Y) (hy₀ : s y₀ = 0) :
    ((∀ y, 0 < s y → e y ∈ range L) ∧ (∀ y, s y < 0 → e y ∈ range R)) ∨
      ((∀ y, 0 < s y → e y ∈ range R) ∧ (∀ y, s y < 0 → e y ∈ range L)) := by
  have hclosed := copies_closed A
  have hsplit (T : Set Y) (hT : IsPreconnected T) (hT0 : ∀ y ∈ T, s y ≠ 0) :
      T ⊆ e ⁻¹' range L ∨ T ⊆ e ⁻¹' range R := by
    apply (isPreconnected_iff_subset_of_disjoint_closed.mp hT)
      (e ⁻¹' range L) (e ⁻¹' range R)
      (hclosed.1.preimage he.continuous) (hclosed.2.preimage he.continuous)
    · intro y _
      have hc : e y ∈ range L ∪ range R := by rw [whole_cover]; trivial
      exact hc
    · apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hL, hR⟩
      have hB : e y ∈ L '' A := by rw [← (whole_intersection A hA).1]; exact ⟨hL, hR⟩
      exact hT0 y hy ((hz y).mp hB)
  have hP := hsplit {y | 0 < s y} hp (fun _ h => ne_of_gt h)
  have hN := hsplit {y | s y < 0} hn (fun _ h => ne_of_lt h)
  have hnonempty : (range e ∩ (L '' A)).Nonempty :=
    ⟨e y₀, mem_range_self y₀, (hz y₀).mpr hy₀⟩
  have hnot := seam_open_not_subset_copies A hA hd (range e) he.isOpen_range hnonempty
  have hsameL (hPL : {y | 0 < s y} ⊆ e ⁻¹' range L)
      (hNL : {y | s y < 0} ⊆ e ⁻¹' range L) : False := by
    apply hnot.1
    rintro _ ⟨y, rfl⟩
    rcases lt_trichotomy (s y) 0 with h | h | h
    · exact hNL h
    · rcases (hz y).mpr h with ⟨b, _, he⟩
      exact ⟨b, he⟩
    · exact hPL h
  have hsameR (hPR : {y | 0 < s y} ⊆ e ⁻¹' range R)
      (hNR : {y | s y < 0} ⊆ e ⁻¹' range R) : False := by
    apply hnot.2
    rintro _ ⟨y, rfl⟩
    rcases lt_trichotomy (s y) 0 with h | h | h
    · exact hNR h
    · have hB := (hz y).mpr h
      rw [(whole_intersection A hA).2] at hB
      rcases hB with ⟨b, _, he⟩
      exact ⟨b, he⟩
    · exact hPR h
  rcases hP with hPL | hPR <;> rcases hN with hNL | hNR
  · exact (hsameL hPL hNL).elim
  · exact Or.inl ⟨fun _ h => hPL h, fun _ h => hNR h⟩
  · exact Or.inr ⟨fun _ h => hPR h, fun _ h => hNL h⟩
  · exact (hsameR hPR hNR).elim

/-- The TRUE open thickening cover uses the whole actual collar image, including the seam. -/
theorem thickening_open_cover [CompleteSpace X] (hA : IsClosed A)
    (K : Set D) (hK : IsOpen K) (hseam : L '' A ⊆ K) :
    IsOpen (range L ∪ K) ∧ IsOpen (range R ∪ K) ∧
      (range L ∪ K) ∪ (range R ∪ K) = univ ∧
      (range L ∪ K) ∩ (range R ∪ K) = K := by
  have hclosed := copies_closed A
  have hU : range L ∪ K = (range R)ᶜ ∪ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases hr : x ∈ range R
        · exact Or.inr (hseam (by rw [← (whole_intersection A hA).1]; exact ⟨hx, hr⟩))
        · exact Or.inl hr
      · exact Or.inr hx
    · rintro (hx | hx)
      · have hc : x ∈ range L ∪ range R := by rw [whole_cover]; trivial
        exact Or.inl (hc.resolve_right hx)
      · exact Or.inr hx
  have hV : range R ∪ K = (range L)ᶜ ∪ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases hl : x ∈ range L
        · exact Or.inr (hseam (by rw [← (whole_intersection A hA).1]; exact ⟨hl, hx⟩))
        · exact Or.inl hl
      · exact Or.inr hx
    · rintro (hx | hx)
      · have hc : x ∈ range L ∪ range R := by rw [whole_cover]; trivial
        exact Or.inl (hc.resolve_left hx)
      · exact Or.inr hx
  refine ⟨hU ▸ hclosed.2.isOpen_compl.union hK, hV ▸ hclosed.1.isOpen_compl.union hK, ?_, ?_⟩
  · apply eq_univ_iff_forall.mpr
    intro x
    have hc : x ∈ range L ∪ range R := by rw [whole_cover]; trivial
    exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  · ext x
    constructor
    · rintro ⟨hL, hR⟩
      rcases hL with hL | hK'
      · rcases hR with hR | hK'
        · exact hseam (by rw [← (whole_intersection A hA).1]; exact ⟨hL, hR⟩)
        · exact hK'
      · exact hK'
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
end WP.Geometry.MetricDouble

open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.Geometry.HyperbolicModel.FiniteCut
open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

include hz in
/-- The actual physical frontier has dense complement in the SAME original Q subtype. -/
theorem finiteCutBoundary_dense_compl :
    Dense ((boundary (pieceGroup Δ F z) (pieceDomain Δ F z))ᶜ :
      Set (Space (pieceGroup Δ F z) (pieceDomain Δ F z))) := by
  apply Subtype.dense_iff.mpr
  rintro p ⟨x, hx, rfl⟩
  have hxc : x ∈ closure (interior (pieceDomain Δ F z)) := by
    rw [pieceDomain_closure_interior Δ F z hz]
    exact hx
  have hp := mem_closure_image (OrbitSurface.continuous_projection
    (pieceGroup Δ F z)).continuousAt hxc
  apply closure_mono ?_ hp
  rintro y ⟨v, hv, rfl⟩
  refine ⟨⟨OrbitSurface.projection (pieceGroup Δ F z) v, ⟨v, interior_subset hv, rfl⟩⟩, ?_, rfl⟩
  change OrbitSurface.projection (pieceGroup Δ F z) v ∉
    frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))
  have hvI : OrbitSurface.projection (pieceGroup Δ F z) v ∈
      interior (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) := by
    change v ∈ OrbitSurface.projection (pieceGroup Δ F z) ⁻¹' interior _
    rwa [preimage_interior _ _ (pieceDomain_invariant Δ F z)]
  exact fun hf => hf.2 hvI
end WP.Geometry.HyperbolicModel.FiniteCut
