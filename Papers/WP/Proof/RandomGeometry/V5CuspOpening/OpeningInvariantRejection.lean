import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralAction

/-! A measured rejection cover on the actual labelled moduli can be
shrunk along the finite peripheral-sign orbit of each class. It remains
a cover of the intrinsic failure event and is unchanged almost everywhere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane ENNReal Classical

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (Z : Set (Fin n))

private def peripheralSignRepresentative (s : Fin n → Bool) : TotalModuli P Z → TotalModuli P Z :=
  if h : ∃ a, PhysicalPeripheralSigns P a s then
    moduliPeripheralPrecompose P Z h.choose s h.choose_spec
  else id

private theorem continuous_peripheral_sign_representative (s : Fin n → Bool) :
    Continuous (peripheralSignRepresentative P Z s) := by
  unfold peripheralSignRepresentative
  split
  · exact continuous_moduli_peripheral_precompose P Z _ _ _
  · exact continuous_id

/-- Each realized peripheral sign accounts for just one map on the original
marking quotient. The intersection is over all finite sign vectors and
keeps every point in the intrinsic failure event. -/
def openingInvariantRejection (B : Set (TotalModuli P Z)) : Set (TotalModuli P Z) :=
  ⋂ s : Fin n → Bool, peripheralSignRepresentative P Z s ⁻¹' B

theorem measurableSet_opening_invariant_rejection (B : Set (TotalModuli P Z))
    (hB : MeasurableSet B) : MeasurableSet (openingInvariantRejection P Z B) :=
  MeasurableSet.iInter fun s => hB.preimage (continuous_peripheral_sign_representative P Z s).measurable

private theorem mem_opening_invariant_rejection_iff (B : Set (TotalModuli P Z)) (x : TotalModuli P Z) :
    x ∈ openingInvariantRejection P Z B ↔
      ∀ (s : Fin n → Bool) (a : MulAut (Deck R.val)) (ha : PhysicalPeripheralSigns P a s),
        moduliPeripheralPrecompose P Z a s ha x ∈ B := by
  simp only [openingInvariantRejection,mem_iInter,mem_preimage]
  constructor
  · intro h s a ha
    have hex : ∃ a, PhysicalPeripheralSigns P a s := ⟨a,ha⟩
    have hd := h s
    rw [peripheralSignRepresentative,dite_eq_left hex] at hd
    rwa [moduli_peripheral_precompose_same_sign P Z ha hex.choose_spec]
  · intro h s
    unfold peripheralSignRepresentative
    split
    · exact h s _ _
    · change x ∈ B
      simpa only [moduli_peripheral_precompose_one] using
        h (fun _ => false) 1 (physical_peripheral_signs_one P)

theorem opening_invariant_rejection_subset (B : Set (TotalModuli P Z)) :
    openingInvariantRejection P Z B ⊆ B := by
  intro x hx
  have h := (mem_opening_invariant_rejection_iff P Z B x).mp hx
  simpa only [moduli_peripheral_precompose_one P Z] using
    h (fun _ => false) 1 (physical_peripheral_signs_one P)

theorem physical_bad_subset_opening_invariant_rejection (A E : ℝ≥0∞)
    (B : Set (TotalModuli P Z))
    (hB : {y | ¬totalModuliHasOpeningCutoff P Z A E y} ⊆ B) :
    {y | ¬totalModuliHasOpeningCutoff P Z A E y} ⊆ openingInvariantRejection P Z B := by
  intro x hx
  apply (mem_opening_invariant_rejection_iff P Z B x).mpr
  intro s a ha
  exact hB ((total_moduli_opening_cutoff_precompose P Z ha x A E).not.mpr hx)

theorem mem_opening_invariant_rejection_precompose (B : Set (TotalModuli P Z)) (x : TotalModuli P Z)
    (s : Fin n → Bool) (a : MulAut (Deck R.val)) (ha : PhysicalPeripheralSigns P a s) :
    moduliPeripheralPrecompose P Z a s ha x ∈ openingInvariantRejection P Z B ↔
      x ∈ openingInvariantRejection P Z B := by
  have hF (y : TotalModuli P Z) (t : Fin n → Bool) (b : MulAut (Deck R.val))
      (hb : PhysicalPeripheralSigns P b t) (hy : y ∈ openingInvariantRejection P Z B) :
      moduliPeripheralPrecompose P Z b t hb y ∈ openingInvariantRejection P Z B := by
    apply (mem_opening_invariant_rejection_iff P Z B _).mpr
    intro u c hc
    rw [moduli_peripheral_precompose_comp P Z hc hb]
    exact (mem_opening_invariant_rejection_iff P Z B y).mp hy _
      _ (physical_peripheral_signs_mul P hb hc)
  refine ⟨?_,hF x s a ha⟩
  intro hx
  have h := hF _ s a⁻¹ (physical_peripheral_signs_inv P ha) hx
  rw [moduli_peripheral_precompose_comp P Z] at h
  simpa only [mul_inv_cancel,Bool.xor_self,moduli_peripheral_precompose_one P Z] using h

/-- The actual invariant Borel cover requires no extra WP normalization:
it lies between the exact intrinsic failure set and its already
almost-everywhere exact measurable cover. -/
theorem total_opening_cutoff_invariant_borel_rejection (o : ℍ) (A E : ℝ≥0∞)
    (μ : Measure (TotalModuli P Z))
    (hChoquet : ∀ (ι : Type) [Countable ι] (ν : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U ν) :
    let bad := {y | ¬totalModuliHasOpeningCutoff P Z A E y}
    ∃ B : Set (TotalModuli P Z), MeasurableSet B ∧ bad ⊆ B ∧ B =ᵐ[μ] bad ∧
      ∀ (x : TotalModuli P Z) (s : Fin n → Bool) (a : MulAut (Deck R.val))
        (ha : PhysicalPeripheralSigns P a s),
        moduliPeripheralPrecompose P Z a s ha x ∈ B ↔ x ∈ B := by
  intro bad
  obtain ⟨U,hU,hSub,hAE,_⟩ := total_opening_cutoff_borel_rejection P Z o A E μ hChoquet
  let B := openingInvariantRejection P Z U
  have hB : bad ⊆ B := physical_bad_subset_opening_invariant_rejection P Z A E U hSub
  refine ⟨B,measurableSet_opening_invariant_rejection P Z U hU,hB,?_,?_⟩
  · filter_upwards [hAE.mem_iff] with x hx
    exact propext ⟨fun hb => hx.mp (opening_invariant_rejection_subset P Z U hb),fun hy => hB hy⟩
  · exact mem_opening_invariant_rejection_precompose P Z U


/-- The two invariant Borel covers of physical failure and success
intersect only on a null set, while containing every test discrepancy. -/
theorem total_opening_cutoff_invariant_borel_error (o : ℍ) (A E : ℝ≥0∞)
    (μ : Measure (TotalModuli P Z))
    (hChoquet : ∀ (ι : Type) [Countable ι] (ν : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U ν) :
    let bad := {y | ¬totalModuliHasOpeningCutoff P Z A E y}
    ∃ B N : Set (TotalModuli P Z),
      MeasurableSet B ∧ MeasurableSet N ∧ bad ⊆ B ∧ B \ bad ⊆ N ∧ μ N = 0 ∧
      (∀ (x : TotalModuli P Z) (s : Fin n → Bool) (a : MulAut (Deck R.val))
        (ha : PhysicalPeripheralSigns P a s),
        moduliPeripheralPrecompose P Z a s ha x ∈ B ↔ x ∈ B) ∧
      (∀ (x : TotalModuli P Z) (s : Fin n → Bool) (a : MulAut (Deck R.val))
        (ha : PhysicalPeripheralSigns P a s),
        moduliPeripheralPrecompose P Z a s ha x ∈ N ↔ x ∈ N) := by
  intro bad
  obtain ⟨B,hB,hIncl,hBae,hInv⟩ := total_opening_cutoff_invariant_borel_rejection P Z o A E μ hChoquet
  change bad ⊆ B at hIncl
  change B =ᵐ[μ] bad at hBae
  let U := toMeasurable μ badᶜ
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUae : U =ᵐ[μ] badᶜ :=
    NullMeasurableSet.toMeasurable_ae_eq ⟨Bᶜ,hB.compl,hBae.compl.symm⟩
  let C := openingInvariantRejection P Z U
  have hC : badᶜ ⊆ C := by
    intro x hx
    apply (mem_opening_invariant_rejection_iff P Z U x).mpr
    intro s a ha
    apply subset_toMeasurable μ badᶜ
    change ¬¬totalModuliHasOpeningCutoff P Z A E (moduliPeripheralPrecompose P Z a s ha x)
    exact fun h => hx ((total_moduli_opening_cutoff_precompose P Z ha x A E).not.mp h)
  have hCae : C =ᵐ[μ] badᶜ := by
    filter_upwards [hUae.mem_iff] with x hx
    exact propext ⟨fun hy => hx.mp (opening_invariant_rejection_subset P Z U hy),fun hy => hC hy⟩
  let N := B ∩ C
  have hNae : N =ᵐ[μ] (∅ : Set (TotalModuli P Z)) := by
    simpa only [inter_compl_self] using hBae.inter hCae
  refine ⟨B,N,hB,hB.inter (measurableSet_opening_invariant_rejection P Z U hU),
    hIncl,fun _ hx => ⟨hx.1,hC hx.2⟩,?_,hInv,?_⟩
  · simpa only [sdiff_empty] using (ae_eq_set.mp hNae).1
  · intro x s a ha
    exact and_congr (hInv x s a ha) (mem_opening_invariant_rejection_precompose P Z U x s a ha)


end WP.V5.CuspOpening
