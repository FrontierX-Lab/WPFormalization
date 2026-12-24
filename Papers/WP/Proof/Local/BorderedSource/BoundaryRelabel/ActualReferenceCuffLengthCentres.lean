import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineEdgeReplacementTracer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineLoopTracer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTraceExponentialMinima
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! A fixed actual axial length per original cuff simultaneously
determines the real twist origins of the complete reference pants. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.V5.Local.BasedCarrier (IsAxial)
open WP.V5.Local.BorderedSource (marked_reference_axis_is_axial)
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

private theorem physical_length_centre_of_positive_trace (f T : ℝ → ℝ) (p : ℝ)
    (hT : ∀ t, 2 < T t) (hF : ∀ t, f t = 2 * Real.arcosh (T t / 2))
    (hL : StrictAntiOn T (Iic p)) (hR : StrictMonoOn T (Ici p)) :
    StrictAntiOn f (Iic p) ∧ StrictMonoOn f (Ici p) := by
  have hComp {s t : ℝ} (hle : T s < T t) : f s < f t := by
    rw [hF,hF]
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (Real.arcosh_lt_arcosh (by linarith [hT s]) (by linarith [hT t])).mpr
      (by linarith)
  exact ⟨fun _ hs _ ht hst => hComp (hL hs ht hst),fun _ hs _ ht hst => hComp (hR hs ht hst)⟩

set_option maxHeartbeats 1800000 in
-- The two geometric cases elaborate on the same marked length-dependent slice.
/-- The same fixed original deck word at each cuff has a strict minimum
under its own physical twist and is invariant under every spectator.
The words depend only on the original complete reference pants. -/
theorem original_reference_pants_has_fixed_twist_length_centres_and_axial
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    (E : ReferencePants R P g) :
    ∃ d : Fin (pantsDimension g n) → Deck R.val,
      (∀ (i j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom (d i)) = physicalLength (rho.val.hom (d i))) ∧
      (∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
        (rho : BorderedWP.MarkedRepresentation P L)
        (tau : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) →
        ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((tau t).val.hom (d i))) (Iic c) ∧
          StrictMonoOn (fun t => physicalLength ((tau t).val.hom (d i))) (Ici c)) ∧
      (∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
        (rho : BorderedWP.MarkedRepresentation P L), IsAxial (rho.val.hom (d i))) := by
  classical
  let m := pantsDimension g n
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let C := actualReferencePantsCut R l P E
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let T := cutData l.group C.classes C.injective C.simple C.disjoint hf β
  have hChoose (i : Fin m) : ∃ d : Deck R.val,
      (∀ j : Fin m, i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom d) = physicalLength (rho.val.hom d)) ∧
      (∀ {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)
        (tau : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) →
        ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((tau t).val.hom d)) (Iic c) ∧
          StrictMonoOn (fun t => physicalLength ((tau t).val.hom d)) (Ici c)) ∧
      (∀ {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L),
        IsAxial (rho.val.hom d)) := by
    by_cases hEq : T.edgeVertex (i, 0) = T.edgeVertex (i, 1)
    · obtain ⟨S,hSpectator,hActive⟩ :=
        original_native_fine_loop_edge_has_stable_length_tracer E l i hf hEq
      refine ⟨S.stableLetter,hSpectator,?_,fun rho => original_stable_letter_image_axial E i S rho⟩
      intro L rho tau hTw
      obtain ⟨a,b,hBound,hLength⟩ := hActive rho tau hTw
      obtain ⟨c,hL,hR⟩ := abs_trace_one_crossing_has_strict_centre a b (fun t => by
        have h := (hBound (2*t)).le
        rwa [show 2*t/2 = t by ring] at h)
      let Q (t : ℝ) := |a * Real.exp (t / 2) + b * Real.exp (-(t / 2))|
      refine ⟨2*c,physical_length_centre_of_positive_trace _ Q (2*c) hBound hLength ?_ ?_⟩
      · intro u hu v hv huv
        exact hL (show u / 2 ∈ Iic c from by simp only [mem_Iic] at hu ⊢; linarith)
          (show v / 2 ∈ Iic c from by simp only [mem_Iic] at hv ⊢; linarith)
          (by linarith)
      · intro u hu v hv huv
        exact hR (show u / 2 ∈ Ici c from by simp only [mem_Ici] at hu ⊢; linarith)
          (show v / 2 ∈ Ici c from by simp only [mem_Ici] at hv ⊢; linarith)
          (by linarith)
    · let K := {j : Fin m // j ≠ i}
      let e := Fintype.equivFin K
      let ι : Fin (Fintype.card K) ↪ Fin m :=
        ⟨fun j => (e.symm j).val,Subtype.val_injective.comp e.symm.injective⟩
      have hOmit (j : Fin m) : j ∉ range ι ↔ j = i := by
        constructor
        · intro hn
          by_contra hne
          exact hn ⟨e ⟨j,hne⟩,congrArg Subtype.val (e.symm_apply_apply ⟨j,hne⟩)⟩
        · rintro rfl ⟨q,hq⟩
          exact (e.symm q).property hq
      obtain ⟨b,hSpectator,hActive⟩ :=
        original_fine_nonloop_edge_has_replacement_length_tracer E l ι i hOmit hf hEq
      refine ⟨b.deck,hSpectator,?_,fun rho => marked_reference_axis_is_axial rho l b⟩
      intro L rho tau hTw
      obtain ⟨a₀,a₁,a₂,ha₀,ha₁,hBound,hLength⟩ := hActive rho tau hTw
      have hNe (t : ℝ) : a₀ * Real.exp t + a₁ * Real.exp (-t) + a₂ ≠ 0 := by
        intro h
        have h' := hBound t
        rw [h,abs_zero] at h'
        norm_num at h'
      obtain ⟨c,hL,hR⟩ := abs_trace_two_exponentials_has_strict_centre a₀ a₁ a₂ ha₀ ha₁ hNe
      exact ⟨c,physical_length_centre_of_positive_trace _ _ c hBound hLength hL hR⟩
  choose d hd using hChoose
  exact ⟨d,fun i => (hd i).1,fun i => (hd i).2.1,fun i => (hd i).2.2⟩

/-- The same original fixed tracers read strictly centered physical twist lengths. -/
theorem original_reference_pants_has_fixed_twist_length_centres
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    (E : ReferencePants R P g) :
    ∃ d : Fin (pantsDimension g n) → Deck R.val,
      (∀ (i j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom (d i)) = physicalLength (rho.val.hom (d i))) ∧
      (∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
        (rho : BorderedWP.MarkedRepresentation P L)
        (tau : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) →
        ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((tau t).val.hom (d i))) (Iic c) ∧
          StrictMonoOn (fun t => physicalLength ((tau t).val.hom (d i))) (Ici c)) := by
  obtain ⟨d,hSpectator,hCentre,_⟩ :=
    original_reference_pants_has_fixed_twist_length_centres_and_axial E
  exact ⟨d,hSpectator,hCentre⟩

end WP.V5.BoundaryRelabelProposal
