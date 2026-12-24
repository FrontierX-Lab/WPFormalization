import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCuffLengthCentres
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSampledTraceCentre

/-! The original reference pants supply fixed transverse words together
with their exact positive one- or two-crossing physical trace profiles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.V5.Local.BasedCarrier (IsAxial)
open WP.V5.Local.BorderedSource (marked_reference_axis_is_axial)
open WP.V5.Spectral.ActualCuspCountProof WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}

/-- The actual chosen transverse words in the original complete pants, their
spectator invariance, and their positive axial profiles under the physical twist. -/
structure ActualOriginReferenceTraceProfiles (D : ReferencePants R P g) where
  tracer : Fin (pantsDimension g n) → Deck R.val
  rate : Fin (pantsDimension g n) → ℝ
  rate_pos : ∀ i, 0 < rate i
  spectator : ∀ (i j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
    (ρ σ : BorderedWP.MarkedRepresentation P L) (t : ℝ),
    BorderedWP.PhysicalTwistRelation D j ρ σ t →
    physicalLength (σ.val.hom (tracer i)) = physicalLength (ρ.val.hom (tracer i))
  axial : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L), IsAxial (ρ.val.hom (tracer i))
  profile : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L) (σ : ℝ → BorderedWP.MarkedRepresentation P L),
    (∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) →
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ,
      let T := a*Real.exp (rate i*t)+b*Real.exp (-(rate i*t))+c
      2 < T ∧ physicalLength ((σ t).val.hom (tracer i)) = 2*Real.arcosh (T/2)

private theorem actual_origin_one_crossing_coefficient_ne_zero (a b : ℝ)
    (hTrace : ∀ t : ℝ, 2 ≤ |a*Real.exp t+b*Real.exp (-t)|) : a ≠ 0 := by
  rintro rfl
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hLim : Tendsto (fun t : ℝ => |b*Real.exp (-t)|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero,abs_zero] using (tendsto_const_nhds.mul hExp).abs
  have hBad := ge_of_tendsto hLim (.of_forall fun t => by simpa only [zero_mul,zero_add] using hTrace t)
  norm_num at hBad

set_option maxHeartbeats 1900000 in
-- The exact fine-edge replacement or stable-letter tracer is retained with its original coefficients.
/-- Every original complete reference pants decomposition supplies these
fixed physical tracer words and exact positive profiles. -/
def actualOriginReferenceTraceProfiles (D : ReferencePants R P g) :
    ActualOriginReferenceTraceProfiles D := by
  classical
  let I := Fin (pantsDimension g n)
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let C := actualReferencePantsCut R l P D
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let T := cutData l.group C.classes C.injective C.simple C.disjoint hf β
  have hChoose (i : I) : ∃ (d : Deck R.val) (r : ℝ), 0 < r ∧
      (∀ j : I, i ≠ j → ∀ {L : Fin n → ℝ}
        (ρ σ : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D j ρ σ t →
        physicalLength (σ.val.hom d) = physicalLength (ρ.val.hom d)) ∧
      (∀ {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L), IsAxial (ρ.val.hom d)) ∧
      ∀ {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
        (σ : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ,
          let T := a*Real.exp (r*t)+b*Real.exp (-(r*t))+c
          2 < T ∧ physicalLength ((σ t).val.hom d) = 2*Real.arcosh (T/2) := by
    by_cases hEq : T.edgeVertex (i, 0) = T.edgeVertex (i, 1)
    · obtain ⟨S,hSpectator,hActive⟩ := original_native_fine_loop_edge_has_stable_length_tracer D l i hf hEq
      refine ⟨S.stableLetter,1/2,by norm_num,hSpectator,
        fun ρ => original_stable_letter_image_axial D i S ρ,?_⟩
      intro L ρ σ hTw
      obtain ⟨a,b,hT,hLen⟩ := hActive ρ σ hTw
      have hUnit (t : ℝ) : 2 ≤ |a*Real.exp t+b*Real.exp (-t)| := by
        have ht := (hT (2*t)).le
        rwa [show 2*t/2=t by ring] at ht
      have ha := actual_origin_one_crossing_coefficient_ne_zero a b hUnit
      have hb := actual_origin_one_crossing_coefficient_ne_zero b a (fun t => by
        simpa only [neg_neg,add_comm] using hUnit (-t))
      have hT' (t : ℝ) : 2 < |a*Real.exp (1/2*t)+b*Real.exp (-(1/2*t))+0| := by
        simpa only [add_zero,show (1 : ℝ)/2*t=t/2 by ring] using hT t
      obtain ⟨a',b',c',ha',hb',hRead⟩ := actual_origin_absolute_trace_positive_coefficients
        a b 0 (1/2) ha hb (by norm_num) hT'
      refine ⟨a',b',c',ha',hb',fun t => ⟨hRead t ▸ hT' t,?_⟩⟩
      rw [hLen,←hRead]
      simp only [add_zero,show (1 : ℝ)/2*t=t/2 by ring]
    · let J := {j : I // j ≠ i}
      let e := Fintype.equivFin J
      let ι : Fin (Fintype.card J) ↪ I :=
        ⟨fun j => (e.symm j).val,Subtype.val_injective.comp e.symm.injective⟩
      have hOmit (j : I) : j ∉ range ι ↔ j = i := by
        constructor
        · intro hn
          by_contra hne
          exact hn ⟨e ⟨j,hne⟩,congrArg Subtype.val (e.symm_apply_apply ⟨j,hne⟩)⟩
        · rintro rfl ⟨q,hq⟩
          exact (e.symm q).property hq
      obtain ⟨B,hSpectator,hActive⟩ :=
        original_fine_nonloop_edge_has_replacement_length_tracer D l ι i hOmit hf hEq
      refine ⟨B.deck,1,one_pos,hSpectator,fun ρ => marked_reference_axis_is_axial ρ l B,?_⟩
      intro L ρ σ hTw
      obtain ⟨a,b,c,ha,hb,hT,hLen⟩ := hActive ρ σ hTw
      obtain ⟨a',b',c',ha',hb',hRead⟩ := actual_origin_absolute_trace_positive_coefficients
        a b c 1 ha hb one_pos (by simpa only [one_mul] using hT)
      refine ⟨a',b',c',ha',hb',fun t => ⟨?_,?_⟩⟩
      · rw [←hRead]
        simpa only [one_mul] using hT t
      · rw [hLen,←hRead,one_mul]
  choose d r h using hChoose
  exact ⟨d,r,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,fun i => (h i).2.2.2⟩

end WP.V5.Brownian.BC
