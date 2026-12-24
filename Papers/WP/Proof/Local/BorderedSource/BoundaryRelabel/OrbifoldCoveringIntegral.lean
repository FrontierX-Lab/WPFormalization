import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldCoveringMass
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Global unfoldings between actual quotient atlases are determined by the
same marked measure and the subgroup inclusion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace WP.V5.BoundaryRelabelProposal

/-- Countable finite-isotropy charts identifying a quotient's measure with
one marked measure. -/
structure MeasuredOrbitCharts (K : Type*) {X Q : Type*} [Group K] [MulAction K X]
    [MeasurableSpace X] [MeasurableSpace Q] (μ : Measure X) (π : X → Q) (ν : Measure Q) where
  domain : ℕ → Set X
  stabilizer : ℕ → Subgroup K
  finite : ∀ i, Finite (stabilizer i)
  measurable_domain : ∀ i, MeasurableSet (domain i)
  measurable_image : ∀ i, MeasurableSet (π '' domain i)
  invariant : ∀ i (h : stabilizer i), (fun x : X => h.val • x) '' domain i = domain i
  separated : ∀ i k, k ∉ stabilizer i → Disjoint ((fun x : X => k • x) '' domain i) (domain i)
  cover : (⋃ i, π '' domain i) = univ
  measure_eq : ∀ i, ν.restrict (π '' domain i) =
    ((Nat.card (stabilizer i) : ℝ≥0∞))⁻¹ • ((μ.restrict (domain i)).map π)

variable {K X Q Z : Type*} [Group K] [MulAction K X]
  [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace Z]

/-- Sum of a subgroup-quotient test over the prescribed right coset representatives. -/
def coverOrbitSum (H : Subgroup K) (ρ : X → Z) (f : Z → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' c : K ⧸ H, f (ρ (c.out⁻¹ • x))

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- The marked orbit sum is unchanged by moving within the parent fibre. -/
theorem coverOrbitSum_invariant (H : Subgroup K) (ρ : X → Z)
    (hρ : ∀ x y, ρ x = ρ y ↔ ∃ h : H, h • x = y)
    (f : Z → ℝ≥0∞) (g : K) (x : X) : coverOrbitSum H ρ f (g • x) = coverOrbitSum H ρ f x := by
  let e : K ⧸ H ≃ K ⧸ H := MulAction.toPerm g⁻¹
  unfold coverOrbitSum
  rw [← e.tsum_eq (fun c : K ⧸ H => f (ρ (c.out⁻¹ • x)))]
  apply tsum_congr
  intro c
  have hC : QuotientGroup.mk (s := H) (g⁻¹ * c.out) = QuotientGroup.mk (e c).out := by
    change QuotientGroup.mk (s := H) (g⁻¹ • c.out) = _
    rw [MulAction.Quotient.mk_smul_out]
    exact (Quotient.out_eq (e c)).symm
  have hH : c.out⁻¹ * g * (e c).out ∈ H := by
    simpa only [mul_inv_rev, inv_inv] using QuotientGroup.eq.mp hC
  have he : ρ ((e c).out⁻¹ • x) = ρ (c.out⁻¹ • (g • x)) := by
    refine (hρ _ _).mpr ⟨⟨_, hH⟩, ?_⟩
    change (c.out⁻¹ * g * (e c).out) • ((e c).out⁻¹ • x) = c.out⁻¹ • (g • x)
    rw [← mul_smul, mul_inv_cancel_right, mul_smul]
  rw [he]

/-- The full nonnegative orbifold integral over a subgroup quotient equals the
integral of its coset sum on the parent quotient. Finite chart stabilizers
are counted with their actual multiplicities at both levels. -/
theorem orbifoldCover_lintegral [Countable K]
    (μ : Measure X) (ν : Measure Q) (η : Measure Z) (H : Subgroup K)
    (π : X → Q) (ρ : X → Z) (p : Z → Q) (σ : Q → X)
    (hπM : Measurable π) (hρM : Measurable ρ) (hpM : Measurable p) (hσM : Measurable σ)
    (hσ : Function.RightInverse σ π) (hπρ : ∀ x, π x = p (ρ x))
    (hπ : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hρ : ∀ x y, ρ x = ρ y ↔ ∃ h : H, h • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (C : MeasuredOrbitCharts K μ π ν) (D : MeasuredOrbitCharts H μ ρ η)
    (f : Z → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun q => ∑' c : K ⧸ H, f (ρ (c.out⁻¹ • σ q))) ∧
      (∫⁻ q, ∑' c : K ⧸ H, f (ρ (c.out⁻¹ • σ q)) ∂ν) = ∫⁻ z, f z ∂η := by
  classical
  let : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  have hρg (c : K ⧸ H) : Measurable (fun q => ρ (c.out⁻¹ • σ q)) :=
    hρM.comp ((hPres _).measurable.comp hσM)
  refine ⟨Measurable.tsum (fun c => hf.comp (hρg c)), ?_⟩
  let κ (q : Q) := Measure.sum (fun c : K ⧸ H => Measure.dirac (ρ (c.out⁻¹ • σ q)))
  have hκ : Measurable κ := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hEval (q : Q) : κ q B = coverOrbitSum H ρ (B.indicator 1) (σ q) := by
      simp only [κ, coverOrbitSum, Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]
    simp_rw [hEval]
    exact Measurable.tsum (fun c => (measurable_const.indicator hB).comp (hρg c))
  have hK : ν.bind κ = η := by
    let W (i : ℕ × ℕ) := (ρ '' D.domain i.2) ∩ p ⁻¹' (π '' C.domain i.1)
    have hCover : (⋃ i, W i) = univ := by
      apply eq_univ_iff_forall.mpr
      intro z
      obtain ⟨i, hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp C.cover (p z))
      obtain ⟨j, hj⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp D.cover z)
      exact mem_iUnion.mpr ⟨(i, j), hj, hi⟩
    apply Measure.ext_of_iUnion_eq_univ hCover
    rintro ⟨i, j⟩
    ext A hA
    let U := C.domain i
    let V := D.domain j
    let B := A ∩ W (i, j)
    have hUi : MeasurableSet (π '' U) := C.measurable_image i
    have hVj : MeasurableSet (ρ '' V) := D.measurable_image j
    have hBM : MeasurableSet B := hA.inter (hVj.inter (hUi.preimage hpM))
    have hBV : B ⊆ ρ '' V := fun _ hz => hz.2.1
    have hBU : p '' B ⊆ π '' U := fun _ ⟨z, hz, he⟩ => he ▸ hz.2.2
    have hκf (q : Q) : κ q B = coverOrbitSum H ρ (B.indicator 1) (σ q) := by
      simp only [κ, coverOrbitSum, Measure.sum_apply _ hBM, Measure.dirac_apply' _ hBM]
    have hpκ : ∀ q ∉ π '' U, κ q B = 0 := by
      intro q hq
      rw [hκf, coverOrbitSum]
      calc
        _ = ∑' _ : K ⧸ H, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro c
          apply indicator_of_notMem
          intro hb
          apply hq
          have he : π (c.out⁻¹ • σ q) = π (σ q) :=
            ((hπ (σ q) (c.out⁻¹ • σ q)).mpr ⟨c.out⁻¹, rfl⟩).symm
          rw [hπρ, hσ q] at he
          exact he ▸ hBU ⟨_, hb, rfl⟩
        _ = 0 := tsum_zero
    have hF (x : X) : κ (π x) B = coverOrbitSum H ρ (B.indicator 1) x := by
      rw [hκf]
      obtain ⟨g, hg⟩ := (hπ x (σ (π x))).mp (hσ (π x)).symm
      rw [← hg, coverOrbitSum_invariant H ρ hρ]
    have hInd : (π '' U).indicator (fun q => κ q B) = fun q => κ q B := by
      funext q
      by_cases hq : q ∈ π '' U
      · exact indicator_of_mem hq _
      · rw [indicator_of_notMem hq, hpκ q hq]
    have hLeft : ν.bind κ B = ((Nat.card (C.stabilizer i) : ℝ≥0∞))⁻¹ *
        (∫⁻ x in U, coverOrbitSum H ρ (B.indicator 1) x ∂μ) := by
      have hκB : Measurable (fun q => κ q B) := (Measure.measurable_coe hBM).comp hκ
      rw [Measure.bind_apply hBM hκ.aemeasurable, ← hInd, lintegral_indicator hUi, C.measure_eq i,
        lintegral_smul_measure, lintegral_map hκB hπM]
      simp_rw [hF]
      rfl
    have hRight : η B = ((Nat.card (D.stabilizer j) : ℝ≥0∞))⁻¹ * μ (V ∩ ρ ⁻¹' B) := by
      have he := congrArg (fun m : Measure Z => m B) (D.measure_eq j)
      rw [Measure.restrict_apply hBM, inter_eq_left.mpr hBV, Measure.smul_apply,
        Measure.map_apply hρM hBM, Measure.restrict_apply (hBM.preimage hρM), inter_comm] at he
      exact he
    let : Finite (C.stabilizer i) := C.finite i
    let : Finite (D.stabilizer j) := D.finite j
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change ν.bind κ B = η B
    rw [hLeft, hRight]
    exact orbitChart_coset_indicator_unfold μ H π ρ p hπρ hπ hρ hρM hPres U V
      (C.measurable_domain i) (D.measurable_domain j) (C.stabilizer i) (D.stabilizer j)
      (C.invariant i) (C.separated i) (D.invariant j) (D.separated j) B hBM hBV hBU
  rw [← hK, Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro q
  simp only [κ, lintegral_sum_measure, lintegral_dirac' _ hf]

end WP.V5.BoundaryRelabelProposal
