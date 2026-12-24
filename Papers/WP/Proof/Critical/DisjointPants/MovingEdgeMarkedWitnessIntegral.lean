import Papers.WP.Proof.Critical.DisjointPants.Integration

/-! Actual marked Campbell loss is bounded by augmented physical cuts
on the same WP sample. Each old slot keeps its original length window;
only the genuinely new slots enter the witness length budget. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Critical.DisjointPants

open WP WP.External Set MeasureTheory
open scoped BigOperators ENNReal Classical

/-- The original old windows and the physical simplex in the new lengths. -/
def movingWitnessLengthBox {r k : ℕ} (ι : Fin r ↪ Fin k) (I : Fin r → Set ℝ)
    (B : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, x (ι i) ∈ I i) ∧ ∑ j ∈ Finset.univ.filter (· ∉ range ι), x j ≤ B}

private theorem movingWitnessLengthBox_measurable {r k : ℕ}
    (ι : Fin r ↪ Fin k) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (B : ℝ) :
    MeasurableSet (movingWitnessLengthBox ι I B) := by
  have hOld : MeasurableSet {x : Fin k → ℝ | ∀ i, x (ι i) ∈ I i} := by
    have he : {x : Fin k → ℝ | ∀ i, x (ι i) ∈ I i} =
        ⋂ i, (fun x : Fin k → ℝ => x (ι i)) ⁻¹' I i := by ext x; simp
    rw [he]
    exact MeasurableSet.iInter (fun i => (hI i).preimage (measurable_pi_apply _))
  have hNew : Measurable (fun x : Fin k → ℝ => ∑ j ∈ Finset.univ.filter (· ∉ range ι), x j) :=
    Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)
  exact hOld.inter (measurableSet_le hNew measurable_const)

/-- Length indicator for a marked witness cut. -/
def movingWitnessLengthTest {r k : ℕ} (ι : Fin r ↪ Fin k) (I : Fin r → Set ℝ)
    (B : ℝ) : (Fin k → ℝ) → ℝ≥0∞ :=
  (movingWitnessLengthBox ι I B).indicator (fun _ => 1)

private theorem movingWitnessLengthTest_measurable {r k : ℕ}
    (ι : Fin r ↪ Fin k) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (B : ℝ) :
    Measurable (movingWitnessLengthTest ι I B) :=
  measurable_const.indicator (movingWitnessLengthBox_measurable ι I hI B)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

/-- Each augmented cut retains the selected old slots and its own
prescribed marked incidence in the actual cut orbit. -/
abbrev MovingWitnessMark (g n r : ℕ)
    (W : ∀ ν : Fin 3, (Fin r ↪ Fin (r+ν.val)) → T.Orbit g n (r+ν.val) → Prop) :=
  Σ ν : Fin 3, Σ ι : Fin r ↪ Fin (r+ν.val), {o : T.Orbit g n (r+ν.val) // W ν ι o}

variable (W : ∀ ν : Fin 3, (Fin r ↪ Fin (r+ν.val)) → T.Orbit g n (r+ν.val) → Prop)

private abbrev markedWitnessTuples (X : G.Moduli g n (fun _=>0)) :=
  Σ m : MovingWitnessMark T g n r W,
    {τ : Fin (r+m.1.val) → H.Primitive g n X // T.orbitMem m.2.2.val X τ}

/-- Literal weighted count of the finite collection of marked witness
orbits on the original surface. It distinguishes the old physical order. -/
def movingMarkedWitnessCount (I : Fin r → Set ℝ) (B : ℝ)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑ m : MovingWitnessMark T g n r W, T.orbitSum m.2.2.val (movingWitnessLengthTest m.2.1 I B) X

theorem movingMarkedWitnessCount_measurable
    (MI : MirzakhaniIntegration G H T) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (B : ℝ) :
    Measurable (movingMarkedWitnessCount T W I B) := by
  apply Finset.measurable_sum
  intro m _
  exact MI.orbitSum_measurable m.2.2.val _ (movingWitnessLengthTest_measurable m.2.1 I hI B)

/-- Each rejected original disjoint tuple contributes at most once to
the augmented physical witness count after selecting a witness. The
selection is only pointwise, and the readback recovers every old marked
primitive in its old order. -/
theorem rejected_disjoint_tuples_le_moving_marked_witness_count
    (I : Fin r → Set ℝ) (B L : ℝ) (X : G.Moduli g n (fun _=>0))
    (bad : {p : OrderedTuple T X L // ∀ i, H.length (p.val.val i) ∈ I i} → Prop)
    (hWitness : ∀ p, bad p → ∃ m : MovingWitnessMark T g n r W,
      ∃ (τ : Fin (r+m.1.val) → H.Primitive g n X),
        T.orbitMem m.2.2.val X τ ∧ (∀ i, τ (m.2.1 i)  = p.val.val.val i) ∧
        (∑ j ∈ Finset.univ.filter (· ∉ range m.2.1), H.length (τ j)) ≤ B) :
    (Nat.card {p // bad p} : ℝ≥0∞) ≤ movingMarkedWitnessCount T W I B X := by
  let E := {p // bad p}
  let f (p : E) : markedWitnessTuples T W X :=
    let h := hWitness p.val p.property
    ⟨h.choose,⟨h.choose_spec.choose,h.choose_spec.choose_spec.1⟩⟩
  let read (m : markedWitnessTuples T W X) (i : Fin r) := m.2.val (m.1.2.1 i)
  have hRead (p : E) : read (f p) = p.val.val.val.val :=
    funext (hWitness p.val p.property).choose_spec.choose_spec.2.1
  have hInjective : Function.Injective f := by
    intro p q hp
    have he := (hRead p).symm.trans ((congrArg read hp).trans (hRead q))
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext he)))
  let weight (m : markedWitnessTuples T W X) :=
    movingWitnessLengthTest m.1.2.1 I B (fun j => H.length (m.2.val j))
  have hOne (p : E) : weight (f p) = 1 := by
    apply Set.indicator_of_mem
    refine ⟨fun i => ?_,(hWitness p.val p.property).choose_spec.choose_spec.2.2⟩
    change H.length (read (f p) i) ∈ I i
    rw [hRead p]
    exact p.val.property i
  calc
    _ = ∑' p : E, weight (f p) := by
      change (Nat.card E : ℝ≥0∞) = _
      simp only [hOne,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
        Nat.card_eq_fintype_card]
    _ ≤ ∑' m : markedWitnessTuples T W X, weight m :=
      ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := by rw [ENNReal.tsum_sigma',tsum_fintype]; rfl

/-- The normalized WP expectation of the actual marked witness majorant
is the exact Mirzakhani integral over the same augmented orbit and the
same old and new physical windows. -/
theorem moving_marked_witness_integral
    (MI : MirzakhaniIntegration G H T) (hg : 3≤g)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (B : ℝ) :
    (∫⁻ X, movingMarkedWitnessCount T W I B X ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _=>0) univ)⁻¹ *
      ∑ m : MovingWitnessMark T g n r W,
        T.coefficient m.2.2.val *
          ∫⁻ x : Fin (r+m.1.val) → ℝ in {x | ∀ j, 0≤x j},
            movingWitnessLengthTest m.2.1 I B x *
              ENNReal.ofReal ((T.cut m.2.2.val).volumeProduct G x) *
              ∏ j, ENNReal.ofReal (x j) := by
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul]
  congr 1
  unfold movingMarkedWitnessCount
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    exact MI.orbit_integral m.2.2.val (by unfold Stable; omega)
      (fun h => by have he := congrArg Prod.fst h; simp at he; omega)
      (fun h => by have he := congrArg Prod.fst h; simp at he; omega) _
      (movingWitnessLengthTest_measurable m.2.1 I hI B)
  · intro m _
    exact MI.orbitSum_measurable m.2.2.val _ (movingWitnessLengthTest_measurable m.2.1 I hI B)

/-- The normalized WP expectation of the actual rejected tuples is
dominated by the literal marked witness integrals. -/
theorem rejected_disjoint_tuples_expected_le_moving_marked_witness
    (I : Fin r → Set ℝ) (B L : ℝ)
    (bad : ∀ X : G.Moduli g n (fun _=>0),
      {p : OrderedTuple T X L // ∀ i, H.length (p.val.val i) ∈ I i} → Prop)
    (hWitness : ∀ X p, bad X p → ∃ m : MovingWitnessMark T g n r W,
      ∃ (τ : Fin (r+m.1.val) → H.Primitive g n X),
        T.orbitMem m.2.2.val X τ ∧ (∀ i, τ (m.2.1 i)  = p.val.val.val i) ∧
        (∑ j ∈ Finset.univ.filter (· ∉ range m.2.1), H.length (τ j)) ≤ B) :
    (∫⁻ X, (Nat.card {p // bad X p} : ℝ≥0∞) ∂wpProbability G g n) ≤
      ∫⁻ X, movingMarkedWitnessCount T W I B X ∂wpProbability G g n :=
  lintegral_mono (fun X => rejected_disjoint_tuples_le_moving_marked_witness_count
    T W I B L X (bad X) (hWitness X))

end WP.V5.Critical.DisjointPants
