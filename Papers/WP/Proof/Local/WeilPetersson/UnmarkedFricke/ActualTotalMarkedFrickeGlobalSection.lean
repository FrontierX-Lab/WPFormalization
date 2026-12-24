import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeCompactLifts
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization

/-! A single actual normalized pair works on a full prescribed zero/positive
face. The same pair gives a global continuous section of the marked quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.CuspLabels
open WP.V5.Local.BasedCarrier WP.V5.Local.WPSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private theorem total_face_length_eq_zero_iff (L : LengthFace n Z) (i : Fin n) :
    L.val i = 0 ↔ i ∈ Z := by
  refine ⟨fun h => by by_contra hi; exact ((L.property i).2 hi).ne' h, (L.property i).1⟩

/-- The original geometric words that are axial are exactly the same at
all points of one genuine prescribed zero/positive Fricke face. -/
theorem actual_total_axial_word_of_same_face (ρ τ : TotalRepresentation P Z) (w : Deck R.val)
    (hAx : IsAxial (ρ.val.2.hom w)) : IsAxial (τ.val.2.hom w) := by
  let T := markedImage (⟨τ.val.2,τ.property⟩ : MarkedRepresentation P τ.val.1.val)
  have hW : w ≠ 1 := by
    intro h
    apply axial_ne_one hAx
    rw [h,map_one]
  have ht : τ.val.2.hom w ≠ 1 := fun h => hW (τ.property.faithful
    (h.trans τ.val.2.hom.map_one.symm))
  by_contra hNo
  have hPar := (parabolic_iff_not_axial_of_deck T _ ⟨w,rfl⟩ ht).mpr hNo
  obtain ⟨i,a,k,hZero,hK,hEq⟩ := (τ.property.cusps w).mp hPar
  have hi := (total_face_length_eq_zero_iff Z τ.val.1 i).mp hZero
  have hOld := (total_face_length_eq_zero_iff Z ρ.val.1 i).mpr hi
  exact parabolic_not_axial ((ρ.property.cusps w).mpr ⟨i,a,k,hOld,hK,hEq⟩) hAx

/-- The actual total marked quotient has a global continuous section into
its original varying-length representations, normalized at one same pair. -/
theorem exists_continuous_actual_totalMarkedFricke_section :
    ∃ f : TotalMarkedClass P Z → TotalRepresentation P Z,
      Continuous f ∧ Function.RightInverse f (totalMarkedProjection P Z) := by
  classical
  by_cases hn : Nonempty (TotalRepresentation P Z)
  · obtain ⟨ρ₀⟩ := hn
    let r₀ : MarkedRepresentation P ρ₀.val.1.val := ⟨ρ₀.val.2,ρ₀.property⟩
    obtain ⟨a,b,hA,hB,hNon⟩ := actual_marked_fricke_noncommuting_axial_pair r₀
    have hAxA (ρ : TotalRepresentation P Z) := actual_total_axial_word_of_same_face P Z ρ₀ ρ a hA
    have hAxB (ρ : TotalRepresentation P Z) := actual_total_axial_word_of_same_face P Z ρ₀ ρ b hB
    have hWord : ¬ Commute a b := fun h => hNon (h.map ρ₀.val.2.hom)
    let p := totalMarkedProjection P Z
    have hEvery (x : TotalMarkedClass P Z) : ∃ σ : TotalRepresentation P Z,
        p σ = x ∧ ActualTotalFrickePairNormalized P Z a b σ := by
      obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
      let r : MarkedRepresentation P ρ.val.1.val := ⟨ρ.val.2,ρ.property⟩
      have hN : ¬ Commute (r.val.hom a) (r.val.hom b) := fun he =>
        hWord (ρ.property.faithful (by simpa only [map_mul] using he.eq))
      obtain ⟨s,hs,hS⟩ := actual_marked_fricke_normalize_given_axial_pair r a b (hAxA ρ) (hAxB ρ) hN
      let σ : TotalRepresentation P Z := ⟨(ρ.val.1,s.val),s.property⟩
      refine ⟨σ,?_,hS⟩
      exact congrArg (markedSlice P ρ.val.1) hs
    choose f hf hNorm using hEvery
    refine ⟨f,?_,hf⟩
    have hQ : IsQuotientMap p := isQuotientMap_quot_mk
    apply hQ.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro ρ
    obtain ⟨F,hF,hNear⟩ := actual_totalFrickePairNormalization_locally P Z ρ a b (hAxB ρ)
      ⟨f (p ρ),hf (p ρ),hNorm (p ρ)⟩
    exact hF.congr (hNear.mono fun σ h => actual_totalFrickePairNormalized_unique P Z a b
      (F σ) (f (p σ)) h.2 (hNorm (p σ)) (h.1.trans (hf (p σ)).symm))
  · have hEmpty : IsEmpty (TotalMarkedClass P Z) := ⟨fun x =>
      let ⟨ρ,_⟩ := Quot.exists_rep x; hn ⟨ρ⟩⟩
    let := hEmpty
    exact ⟨isEmptyElim,continuous_of_discreteTopology,fun x => isEmptyElim x⟩

/-- The original marked quotient has the topology of a subspace of the
original representation and length space. -/
theorem exists_embedding_actual_totalMarkedFricke :
    ∃ f : TotalMarkedClass P Z → TotalRepresentation P Z, IsEmbedding f := by
  obtain ⟨f,hf,hInverse⟩ := exists_continuous_actual_totalMarkedFricke_section P Z
  have hp : Continuous (totalMarkedProjection P Z) := continuous_quot_mk
  exact ⟨f,hInverse.isEmbedding hp hf⟩

/-- Regularity of the actual marked face follows from the same
concrete global representatives, independently of any FN coordinate chart. -/
theorem actual_totalMarkedFricke_regularSpace : RegularSpace (TotalMarkedClass P Z) := by
  obtain ⟨f,hf⟩ := exists_embedding_actual_totalMarkedFricke P Z
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : RegularSpace (Representation R) := inferInstance
  let : RegularSpace (TotalRepresentation P Z) :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : TotalRepresentation P Z → LengthFace n Z × Representation R)).regularSpace
  exact hf.regularSpace

/-- The actual marked face is Hausdorff in its original quotient topology. -/
theorem actual_totalMarkedFricke_t2Space : T2Space (TotalMarkedClass P Z) := by
  obtain ⟨f,hf⟩ := exists_embedding_actual_totalMarkedFricke P Z
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : T2Space (TotalRepresentation P Z) :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : TotalRepresentation P Z → LengthFace n Z × Representation R)).t2Space
  exact hf.t2Space

end WP.V5.Local.BorderedSource
