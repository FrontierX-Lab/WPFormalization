import Papers.WP.Proof.Local.MarkedSpatialShape

/-! Size bias along a path of ordered slots. Both coordinates of the
offspring mark and the chosen rank are retained throughout. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common

theorem MarkedSpatialShape.code_injective : Function.Injective MarkedSpatialShape.code := by
  intro s
  induction s with
  | node m q ih =>
    rintro ⟨u,v⟩ he
    simp only [code,ordinaryJoinMarkedWord] at he
    have hm := (List.cons.inj he).1
    subst u
    have hh := ordinaryCompletedProjectedForest_eq_of_flatten_eq
      (arity := Prod.fst) (by simp) (List.cons.inj he).2 ?_ ?_
    · have hv : q = v := funext fun i => ih i (congrFun (List.ofFn_injective hh) i)
      rw [hv]
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact (q i).complete
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact (v i).complete

namespace MarkedSpatialShape

open _root_.Classical in
def liftWeight (G : MarkedSpatialShape → ℝ≥0∞) (w : List (ℕ × ℕ)) : ℝ≥0∞ :=
  if h : ReadsProjectedOffspringWord Prod.fst 1 w 0 then G (decode w h).choose else 0

theorem liftWeight_code (G : MarkedSpatialShape → ℝ≥0∞) (s : MarkedSpatialShape) :
    liftWeight G s.code = G s := by
  rw [liftWeight,dite_eq_left s.complete,code_injective (decode s.code s.complete).choose_spec]

def weight (G : MarkedSpatialShape → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, liftWeight G w ∂originalOrdinaryMarkedWordLaw

theorem weight_one : weight (fun _ => 1) = 1 := by
  let := originalOrdinaryMarkedWordLaw_probability
  have hh : liftWeight (fun _ => 1) =ᵐ[originalOrdinaryMarkedWordLaw] fun _ => 1 := by
    filter_upwards [originalOrdinaryMarkedWordLaw_ae_reads] with w hw
    rw [liftWeight,dite_eq_left hw]
  rw [weight,lintegral_congr_ae hh,lintegral_const,measure_univ,mul_one]

theorem weight_branch (G : MarkedSpatialShape → ℝ≥0∞)
    (H : (m : ℕ × ℕ) → Fin m.1 → MarkedSpatialShape → ℝ≥0∞)
    (h : ∀ m q, G (.node m q) = ∑ i, H m i (q i)) :
    weight G = ∑' m, ordinaryMarkedOffspringWeight m * ∑ i, weight (H m i) := by
  let μ := originalOrdinaryMarkedWordLaw
  let := originalOrdinaryMarkedWordLaw_probability
  rw [weight, originalOrdinaryMarkedWordLaw_eq_marked_mixture,lintegral_sum_measure]
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,smul_eq_mul,ordinaryIndependentMarkedWord,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  let ν := Measure.pi fun _ : Fin m.1 => μ
  have he (i : Fin m.1) : MeasurePreserving (fun v => v i) ν μ :=
    measurePreserving_eval (fun _ => μ) i
  have hh : (fun v => liftWeight G (ordinaryJoinMarkedWord m v)) =ᵐ[ν]
      fun v => ∑ i, liftWeight (H m i) (v i) := by
    have hu : ∀ᵐ v ∂ν, ∀ i, ReadsProjectedOffspringWord Prod.fst 1 (v i) 0 :=
      ae_all_iff.mpr fun i => (he i).quasiMeasurePreserving.ae
        originalOrdinaryMarkedWordLaw_ae_reads
    filter_upwards [hu] with v hv
    choose q hq using fun i => decode (v i) (hv i)
    have hjoin : ordinaryJoinMarkedWord m v = (node m q).code := by rw [code, funext hq]
    simp only [hjoin,liftWeight_code,h]
    exact Finset.sum_congr rfl fun i _ => by rw [← hq i,liftWeight_code]
  rw [lintegral_congr_ae hh,lintegral_finsetSum _
    (fun i _ => measurable_of_countable
      (fun v : Fin m.1 → List (ℕ × ℕ) => liftWeight (H m i) (v i)))]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (he i).lintegral_comp (measurable_of_countable (liftWeight (H m i)))

theorem weight_mul (c : ℝ≥0∞) (G : MarkedSpatialShape → ℝ≥0∞) :
    weight (fun s => c * G s) = c * weight G := by
  have hh : liftWeight (fun s => c * G s) = fun w => c * liftWeight G w := by
    funext w
    simp only [liftWeight]
    split <;> simp
  rw [weight,hh,lintegral_const_mul _ (measurable_of_countable _)]; rfl

abbrev SlotWeight := (m : ℕ × ℕ) → Fin m.1 → ℝ≥0∞

def oneStep (F : SlotWeight) :=
  ∑' m, ordinaryMarkedOffspringWeight m * ∑ i, F m i

def generation (F : SlotWeight) : ℕ → MarkedSpatialShape → ℝ≥0∞
  | 0, _ => 1
  | h+1, .node m q => ∑ i, F m i * generation F h (q i)

theorem weight_generation (F : SlotWeight) (h : ℕ) :
    weight (generation F h) = (oneStep F)^h := by
  induction h with
  | zero => rw [pow_zero]; exact weight_one
  | succ h ih =>
    rw [weight_branch _ (fun m i s => F m i * generation F h s)
      (fun m q => by rw [generation]),pow_succ',oneStep,← ENNReal.tsum_mul_right]
    simp_rw [weight_mul,ih,mul_assoc,Finset.sum_mul]
    rfl

end MarkedSpatialShape
end WP.V5.Brownian.BC.OrdinaryOffspring
