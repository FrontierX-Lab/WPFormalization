import Papers.WP.Proof.Local.OriginalTurnApprox

/-! Uniform comparison with continuous label rotation on compact sets of sampled paths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

open private clock_bounds leaf_phase from Papers.WP.Proof.Local.RecordedRerootUniform

theorem turn_modulus (L : Set C(I, ℝ)) (hL : IsCompact L) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ L, ∀ r u s w : I, dist r u < δ → dist s w < δ →
      dist (turnRead r f s) (turnRead u f w) < a := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let F (z : (I × L) × I) := turnRead z.1.1 z.1.2.val z.2
  have hF : Continuous F := continuous_turnRead.comp
    (((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) a ha
  refine ⟨δ,hδ,fun f hf r u s w hr hs => ?_⟩
  exact h (a := ((r,⟨f,hf⟩),s)) (b := ((u,⟨f,hf⟩),w)) (by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_lt (max_lt hr hδ) hs)

theorem planar_signed_uniform (K L : Set C(I, ℝ)) (hK : IsCompact K) (hL : IsCompact L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (t : FiniteTree), M ≤ t.1.numLeaves → finiteNormalizedContourHeight t ∈ K →
      signedPath t.1.numLeaves t ∈ L → StrictAdmissible 0 t.1 t.2 → signedClose (ε / 12) t →
      ∀ (i : LeafNodeIndex t.1) (u : I),
        |(u : ℝ) - ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
          (t.1.numLeaves : ℝ)⁻¹ → ∀ s : I,
        |signedValue t.1.numLeaves (physicalLeafReroot t ((leafNodeOrder t.1 i).val+1)) s -
          labelTurn u (signedPath t.1.numLeaves t) s| < ε := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨δ,hδ,h⟩ := turn_modulus L hL (half_pos hε)
  obtain ⟨M,hM⟩ := clock_bounds C δ ε hδ hε
  refine ⟨M,fun t ht hk hl hS hClose i u hu s => ?_⟩
  obtain ⟨_,hw,hp⟩ := hM t.1.numLeaves ht
  obtain ⟨r,hr,hd⟩ := leaf_phase t i u hu C (hC _ hk)
  obtain ⟨w,hs,he⟩ := turnRead_approx hS _ r hr hClose s
  have hu' := h _ hl _ u w s (hd.trans_lt hp) (hs.trans_lt hw)
  rw [Real.dist_eq] at hu'
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt he hu').trans_eq (by ring))

end WP.V5.Brownian.BC.SelectedChildJoint
