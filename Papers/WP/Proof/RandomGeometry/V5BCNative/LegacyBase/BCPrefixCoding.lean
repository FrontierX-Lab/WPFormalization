import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCFinitePrefixProbability

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

/-- Transport of the same coordinate array along literal shape equality. -/
def coordinateTransport {T U : Shape} (h : T = U) : Coordinates T ≃ᵐ Coordinates U := by
  cases h
  exact MeasurableEquiv.refl _

/-- Unique context/stub/mark reconstruction of every actually surviving original mark. -/
def survivingTipEquiv (h : ℕ) (T : Shape) :
    (Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves) ≃
      {i : Fin T.numLeaves // markedPrefix h T i ≠ none} :=
  Equiv.ofBijective
    (fun q ↦ ⟨decompositionTip h T q.1 q.2, by
      rw [markedPrefix_decompositionTip]
      exact Option.some_ne_none _⟩)
    ⟨fun _ _ he ↦ decompositionTip_injective h T (congrArg Subtype.val he), by
      intro i
      have hi : i.val ∈ Set.range (fun d : Σ d : PrefixDecomposition h T,
          Fin d.val.2.numLeaves ↦ decompositionTip h T d.1 d.2) := by
        rw [range_decompositionTip]
        exact i.property
      obtain ⟨d, hd⟩ := hi
      exact ⟨d, Subtype.ext hd⟩⟩

@[simp]
theorem survivingTipEquiv_val (h : ℕ) (T : Shape)
    (d : Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves) :
    (survivingTipEquiv h T d).val = decompositionTip h T d.1 d.2 := rfl

/-- The actual continuous prefix coordinates belonging to this decomposition. -/
def decompositionCoordinates (h : ℕ) (T : Shape) (d : PrefixDecomposition h T)
    (x : Coordinates T) : Coordinates (d.val.1.val.plug .nil) :=
  (splitContext d.val.1.val d.val.2 (coordinateTransport d.property.symm x)).1

@[fun_prop]
theorem measurable_decompositionCoordinates (h : ℕ) (T : Shape)
    (d : PrefixDecomposition h T) : Measurable (decompositionCoordinates h T d) :=
  measurable_fst.comp ((splitContext d.val.1.val d.val.2).measurable.comp
    (coordinateTransport d.property.symm).measurable)

open Classical in
/-- The actual h-prefix, using the unique literal algorithm decomposition or the cemetery state. -/
def prefixCode (h : ℕ) (T : Shape) (x : Coordinates T) (i : Fin T.numLeaves) :
    PrefixWithCemetery h :=
  if hi : markedPrefix h T i = none then Sum.inl () else
    let d := (survivingTipEquiv h T).symm ⟨i, hi⟩
    Sum.inr ⟨d.1.val.1, decompositionCoordinates h T d.1 x⟩

theorem prefixCode_cemetery (h : ℕ) (T : Shape) (x : Coordinates T)
    (i : Fin T.numLeaves) (hi : markedPrefix h T i = none) :
    prefixCode h T x i = Sum.inl () := by
  classical
  exact dite_eq_left hi

/-- The exact continuous-coordinate graph for every survivor, not merely its context label. -/
theorem prefixCode_decomposition (h : ℕ) (T : Shape) (d : PrefixDecomposition h T)
    (j : Fin d.val.2.numLeaves) (x : Coordinates T) :
    prefixCode h T x (decompositionTip h T d j) =
      Sum.inr (⟨d.val.1, decompositionCoordinates h T d x⟩ : PrefixSpace h) := by
  classical
  have hi : markedPrefix h T (decompositionTip h T d j) ≠ none := by
    rw [markedPrefix_decompositionTip]
    exact Option.some_ne_none _
  unfold prefixCode
  rw [dite_eq_right hi]
  have he : ((survivingTipEquiv h T).symm
      ⟨decompositionTip h T d j, hi⟩) = ⟨d, j⟩ :=
    (survivingTipEquiv h T).symm_apply_apply ⟨d, j⟩
  rw [he]

@[fun_prop]
theorem measurable_prefixCode (h : ℕ) (T : Shape) :
    Measurable (fun p : Coordinates T × Fin T.numLeaves ↦ prefixCode h T p.1 p.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro i
  by_cases hi : markedPrefix h T i = none
  · simpa only [prefixCode, dite_eq_left hi] using
      (measurable_const : Measurable (fun _ : Coordinates T ↦ (Sum.inl () : PrefixWithCemetery h)))
  · let d := (survivingTipEquiv h T).symm ⟨i, hi⟩
    have hm : Measurable (fun x : Coordinates T ↦
        (Sum.inr (⟨d.1.val.1, decompositionCoordinates h T d.1 x⟩ : PrefixSpace h) :
          PrefixWithCemetery h)) :=
      measurable_inr.comp ((measurable_sigma_inclusion d.1.val.1).comp
        (measurable_decompositionCoordinates h T d.1))
    simpa only [prefixCode, dite_eq_right hi] using hm

/-- The same measurable prefix code on the ordinary whole marked-tree carrier. -/
def fullPrefixCode (h : ℕ) (q : FullMarkedCellSpace) : PrefixWithCemetery h :=
  prefixCode h q.1 q.2.1 q.2.2

@[fun_prop]
theorem measurable_fullPrefixCode (h : ℕ) : Measurable (fullPrefixCode h) :=
  measurable_sigma_sections _ fun T ↦ measurable_prefixCode h T

end WP.V5.BC
