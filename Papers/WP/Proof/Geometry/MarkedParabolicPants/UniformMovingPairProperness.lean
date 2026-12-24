import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedPairNormalization
import Papers.WP.Proof.Geometry.MarkedParabolicPants.UniformReducedWordGrowth
import Papers.WP.Proof.Local.T0.PSLActionGeometry
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform compact-set properness for the same real marked deck words. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.FunnelPingPongProof

private theorem finite_lists_length_at_most (N : ℕ) :
    ({l : List (Bool × Bool) | l.length ≤ N} : Set (List (Bool × Bool))).Finite := by
  induction N with
  | zero =>
    have h : {l : List (Bool × Bool) | l.length ≤ 0} = {[]} := by
      ext l
      simp
    rw [h]
    exact Set.finite_singleton _
  | succ n ih =>
    let T : Set ((Bool × Bool) × List (Bool × Bool)) :=
      Set.univ ×ˢ {l | l.length ≤ n}
    have hT : T.Finite := Set.finite_univ.prod ih
    apply ((Set.finite_singleton []).union (hT.image fun p => p.1::p.2)).subset
    intro l hl
    cases l with
    | nil => exact Or.inl rfl
    | cons p l =>
      refine Or.inr ⟨(p,l),⟨mem_univ _,?_⟩,rfl⟩
      change l.length + 1 ≤ n+1 at hl
      exact Nat.le_of_succ_le_succ hl

private theorem closed_ball_orbit_matrix_bounded (R : ℝ) :
    ∃ M : ℝ, ∀ A : SL(2,ℝ), dist (A • UpperHalfPlane.I) UpperHalfPlane.I ≤ R →
      ∀ i j, |A i j| ≤ M := by
  let B : Set SL(2,ℝ) := (fun A : SL(2,ℝ) => A • UpperHalfPlane.I) ⁻¹'
    closedBall UpperHalfPlane.I R
  have hB : IsCompact B :=
    UpperHalfPlane.isProperMap_smul_I.isCompact_preimage (isCompact_closedBall _ _)
  have hC (p : Fin 2 × Fin 2) :
      ∃ M : ℝ, ∀ A ∈ B, |A p.1 p.2| ≤ M := by
    have hc : Continuous (fun A : SL(2,ℝ) => A p.1 p.2) := by fun_prop
    simpa only [Real.norm_eq_abs] using hB.exists_bound_of_continuousOn hc.continuousOn
  choose M hM using hC
  obtain ⟨D,hD⟩ := (Set.finite_range M).bddAbove
  exact ⟨D,fun A hA i j => (hM (i,j) A hA).trans (hD (mem_range_self (i,j)))⟩

private theorem finite_compact_movers_of_word_length_bound (a : ℝ) (K : Set ℍ)
    (hK : IsCompact K)
    (hLength : ∀ M : ℝ, ∃ L : ℝ, ∀ w ≥ a, ∀ g : FreeGroup Bool,
      (∀ i j, |sourceHom w g i j| ≤ M) → (g.toWord.length : ℝ) ≤ L) :
    ({g : FreeGroup Bool | ∃ w ≥ a, ∃ z ∈ K, sourceHom w g • z ∈ K} : Set (FreeGroup Bool)).Finite := by
  obtain ⟨R,hR⟩ := (hK.image (continuous_id.dist (continuous_const (y := UpperHalfPlane.I)))).bddAbove
  have hRad (z : ℍ) (hz : z ∈ K) : dist z UpperHalfPlane.I ≤ R := hR (mem_image_of_mem _ hz)
  obtain ⟨M,hM⟩ := closed_ball_orbit_matrix_bounded (2*R)
  obtain ⟨L,hL⟩ := hLength M
  obtain ⟨N,hN⟩ := exists_nat_gt L
  have hF : ({l : List (Bool × Bool) | l.length ≤ N} : Set (List (Bool × Bool))).Finite :=
    finite_lists_length_at_most N
  apply (hF.preimage FreeGroup.toWord_injective.injOn).subset
  rintro g ⟨w,hw,z,hz,hzg⟩
  let A := sourceHom w g
  have hOrbit : dist (A • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R := by
    have hT := dist_triangle (A • UpperHalfPlane.I) (A • z) UpperHalfPlane.I
    rw [(isometry_smul ℍ A).dist_eq,dist_comm UpperHalfPlane.I z] at hT
    linarith [hT,hRad z hz,hRad _ hzg]
  have hLen : (g.toWord.length : ℝ) ≤ L := hL w hw g (hM A hOrbit)
  change g.toWord.length ≤ N
  exact Nat.cast_le.mp (hLen.trans hN.le)

/-- For all widths in a fixed strict lower range, only finitely many genuine
free words can move between two fixed compact sets upstairs. -/
theorem normalized_pair_finite_compact_movers (a : ℝ) (ha : 2 < a) (K : Set ℍ)
    (hK : IsCompact K) :
    ({g : FreeGroup Bool | ∃ w ≥ a, ∃ z ∈ K, sourceHom w g • z ∈ K} : Set (FreeGroup Bool)).Finite := by
  apply finite_compact_movers_of_word_length_bound a K hK
  intro M
  refine ⟨M / (a - 2),?_⟩
  intro w hw g hM
  exact (le_div_iff₀ (sub_pos.mpr ha)).mpr
    (normalized_pair_word_length_bounded a w M ha hw g hM)

/-- Finitely many common marked words move points within each fixed compact
set over the full width range, including the parabolic endpoint. -/
theorem normalized_pair_finite_compact_movers_at_endpoint (K : Set ℍ) (hK : IsCompact K) :
    ({g : FreeGroup Bool | ∃ w ≥ 2, ∃ z ∈ K, sourceHom w g • z ∈ K} : Set (FreeGroup Bool)).Finite := by
  apply finite_compact_movers_of_word_length_bound 2 K hK
  exact fun M => ⟨M,fun w hw g hM => normalized_pair_word_length_bounded_at_endpoint w M hw g hM⟩

/-- Uniform finiteness on a compact parameter interval of the original
relatively marked family, measured in its original upstairs points. -/
theorem moving_pair_finite_compact_movers
    {J : Set ℝ} (hJ : IsCompact J) {a : ℝ} (ha : 2 < a)
    {X Y P Q : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries J X) (hY : SmoothMatrixEntries J Y) (hP : SmoothMatrixEntries J P)
    (hXF : ∀ s ∈ J, inFrame (P s) (X s) = unipotent 1)
    (hYF : ∀ s ∈ J, inFrame (Q s) (Y s) = unipotent 1)
    (hTr : ∀ s ∈ J, Matrix.trace (X s * Y s).val < -2)
    (hWidth : ∀ s ∈ J, a ≤ markedPairWidth (X s) (Y s))
    (K : Set ℍ) (hK : IsCompact K) :
    ({g : FreeGroup Bool | ∃ s ∈ J, ∃ z ∈ K, pairRepresentation (X s) (Y s) g • z ∈ K} :
      Set (FreeGroup Bool)).Finite := by
  let C (s : ℝ) := normalizedMarkedPairFrame (X s) (Y s) (P s)
  have hCentry : SmoothMatrixEntries J C :=
    normalized_marked_pair_frame_smooth hX hY hP hXF hYF hTr
  have hCV : ContinuousOn (fun s => (C s).val) J := by
    change ContinuousOn (fun (s : ℝ) (i j : Fin 2) => C s i j) J
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hCentry i j).continuousOn
  have hC : ContinuousOn C J :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hCV
  let f : ℝ × ℍ → ℍ := fun q => C q.1 • q.2
  let S : Set (ℝ × ℍ) := J ×ˢ K
  have hDom : MapsTo (Prod.fst : ℝ × ℍ → ℝ) S J := fun _ h => h.1
  have hCs : ContinuousOn (fun q : ℝ × ℍ => C q.1) S :=
    hC.comp continuous_fst.continuousOn hDom
  have hf : ContinuousOn f S := hCs.smul continuous_snd.continuousOn
  let K' := f '' S
  have hK' : IsCompact K' := (hJ.prod hK).image_of_continuousOn hf
  apply (normalized_pair_finite_compact_movers a ha K' hK').subset
  rintro g ⟨s,hs,z,hz,hgz⟩
  have Hz : C s • z ∈ K' := ⟨(s,z),⟨hs,hz⟩,rfl⟩
  refine ⟨markedPairWidth (X s) (Y s),hWidth s hs,C s • z,Hz,?_⟩
  have hE : C s * pairRepresentation (X s) (Y s) g * (C s)⁻¹ =
      sourceHom (markedPairWidth (X s) (Y s)) g :=
    normalized_marked_pair_frame_conjugates (X s) (Y s) (P s) (Q s)
      (hXF s hs) (hYF s hs) (hTr s hs) g
  have hx : sourceHom (markedPairWidth (X s) (Y s)) g • (C s • z) =
      C s • (pairRepresentation (X s) (Y s) g • z) := by
    rw [← hE]
    simp only [mul_smul,inv_smul_smul]
  rw [hx]
  exact ⟨(s,pairRepresentation (X s) (Y s) g • z),⟨hs,hgz⟩,rfl⟩

#print axioms moving_pair_finite_compact_movers

end WP.V5.Stage1.MarkedPantsFamilyProposal
