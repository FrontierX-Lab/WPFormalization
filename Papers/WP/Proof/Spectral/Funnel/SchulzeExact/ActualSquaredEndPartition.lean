import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! The original quotient admits a smooth compact interior and exact
squared exterior cutoffs once the open radial end charts are fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Set Function
open scoped BigOperators ContDiff UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ))

/-- The real-valued original quotient pullback in a local physical chart. -/
def actualRadialUpperLift (f : OrbitSurface Γ → ℝ) (z : ℂ) : ℝ :=
  if hz : 0 < z.im then f (OrbitSurface.projection Γ ⟨z, hz⟩) else 0

/-- The upstairs part of an open radial region of the original quotient. -/
def actualRadialUpstairsChart (O : Set (OrbitSurface Γ)) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' (OrbitSurface.projection Γ ⁻¹' O)

theorem isOpen_actualRadialUpstairsChart {O : Set (OrbitSurface Γ)} (hO : IsOpen O) :
    IsOpen (actualRadialUpstairsChart Γ O) :=
  UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (hO.preimage (OrbitSurface.continuous_projection Γ))

theorem actualRadialUpstairsChart_mem_iff {O : Set (OrbitSurface Γ)} (z : ℍ) :
    (z : ℂ) ∈ actualRadialUpstairsChart Γ O ↔ OrbitSurface.projection Γ z ∈ O := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact UpperHalfPlane.coe_injective he ▸ hw
  · exact fun hz => ⟨z, hz, rfl⟩

private theorem contDiffOn_upperLift_piecewise
    (O K : Set (OrbitSurface Γ)) (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (r : OrbitSurface Γ → ℝ)
    (hr : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O))
    (g : ℝ → ℝ) (c : ℝ) (hg : ContDiff ℝ ∞ g)
    (hBoundary : ∀ q ∈ O, q ∉ K → g (r q) = c) :
    ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (O.piecewise (g ∘ r) (fun _ => c)))
      UpperHalfPlane.upperHalfPlaneSet := by
  classical
  have hInner : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (O.piecewise (g ∘ r) (fun _ => c)))
      (actualRadialUpstairsChart Γ O) := by
    apply (hg.comp_contDiffOn hr).congr
    rintro _ ⟨z,hz,rfl⟩
    have hZ : 0 < (z : ℂ).im := z.im_pos
    rw [Function.comp_apply,actualRadialUpperLift,dite_eq_left hZ,
      actualRadialUpperLift,dite_eq_left hZ]
    exact piecewise_eq_of_mem O _ _ (show OrbitSurface.projection Γ z ∈ O from hz)
  have hOuter : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (O.piecewise (g ∘ r) (fun _ => c)))
      (actualRadialUpstairsChart Γ Kᶜ) := by
    apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℂ => c) _).congr
    rintro _ ⟨z,hz,rfl⟩
    have hzK : OrbitSurface.projection Γ z ∉ K := hz
    have hZ : 0 < (z : ℂ).im := z.im_pos
    rw [actualRadialUpperLift,dite_eq_left hZ]
    change O.piecewise (g ∘ r) (fun _ => c) (OrbitSurface.projection Γ z) = c
    by_cases hzO : OrbitSurface.projection Γ z ∈ O
    · rw [piecewise_eq_of_mem O _ _ hzO]
      exact hBoundary _ hzO hzK
    · exact piecewise_eq_of_notMem O _ _ hzO
  apply (hInner.union_of_isOpen hOuter (isOpen_actualRadialUpstairsChart Γ hO)
    (isOpen_actualRadialUpstairsChart Γ hK.isOpen_compl)).mono
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  by_cases hw : OrbitSurface.projection Γ w ∈ K
  · exact Or.inl ((actualRadialUpstairsChart_mem_iff Γ w).mpr (hKO hw))
  · exact Or.inr ((actualRadialUpstairsChart_mem_iff Γ w).mpr hw)

private theorem continuous_of_upperLift {f : OrbitSurface Γ → ℝ}
    (h : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ f) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous f := by
  apply (OrbitSurface.continuous_iff Γ f).mpr
  exact (h.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun z => z.im_pos)).congr fun z => dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)

private theorem contDiffOn_complexLift_of_upperLift {f : OrbitSurface Γ → ℝ}
    (h : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ f) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (f q : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet := by
  apply (Complex.ofRealCLM.contDiff.comp_contDiffOn h).congr
  intro z hz
  have hz' : 0 < z.im := hz
  simp only [ActualPDE.zeroExtendedLift,actualRadialUpperLift,dite_eq_left hz',Function.comp_apply,
    Complex.ofRealCLM_apply]

/-- A single true embedded radial cutoff extends smoothly by zero on the
original surface, and its support stays in the specified closed region. -/
theorem exists_actual_embedded_radial_cutoff
    (O K : Set (OrbitSurface Γ)) (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (r : OrbitSurface Γ → ℝ) (A B : ℝ) (hAB : A < B)
    (hr : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O))
    (hLeft : ∀ q ∈ O, q ∉ K → r q ≤ A) :
    ∃ χ : OrbitSurface Γ → ℝ, Continuous χ ∧ tsupport χ ⊆ K ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ q ∈ O, χ q = physicalEndExteriorCutoff A B (r q)) ∧
      ∀ q ∈ O, B ≤ r q → χ q = 1 := by
  classical
  let χ := O.piecewise (physicalEndExteriorCutoff A B ∘ r) (fun _ => 0)
  have hOn (q : OrbitSurface Γ) (hq : q ∈ O) : χ q = physicalEndExteriorCutoff A B (r q) :=
    piecewise_eq_of_mem O _ _ hq
  have hSmooth : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ χ) UpperHalfPlane.upperHalfPlaneSet :=
    contDiffOn_upperLift_piecewise Γ O K hO hK hKO r hr (physicalEndExteriorCutoff A B) 0
      (physical_end_cutoffs_contDiff A B).1
      (fun q hq hqK => (physical_end_cutoffs_left hAB (hLeft q hq hqK)).1)
  have hSupp : Function.support χ ⊆ K := by
    intro q hq
    by_contra hqK
    apply hq
    by_cases hqO : q ∈ O
    · rw [hOn q hqO]
      exact (physical_end_cutoffs_left hAB (hLeft q hqO hqK)).1
    · exact piecewise_eq_of_notMem O _ _ hqO
  exact ⟨χ,continuous_of_upperLift Γ hSmooth,closure_minimal hSupp hK,
    contDiffOn_complexLift_of_upperLift Γ hSmooth,hOn,
    fun q hq hqr => (hOn q hq).trans (physical_end_cutoffs_right hAB hqr).1⟩

/-- The next original radial multiplier is one on the entire support
of the first, when its plateau begins before the first transition. -/
theorem actual_radial_cutoff_one_on_inner_support
    (O : Set (OrbitSurface Γ)) (r : OrbitSurface Γ → ℝ)
    (A B a b : ℝ) (hAB : A < B) (hab : a < b) (hNest : b ≤ A)
    (χ κ : OrbitSurface Γ → ℝ) (hκ : Continuous κ) (hSupp : tsupport χ ⊆ O)
    (hχRead : ∀ q ∈ O, χ q = physicalEndExteriorCutoff A B (r q))
    (hκRead : ∀ q ∈ O, κ q = physicalEndExteriorCutoff a b (r q)) :
    ∀ q ∈ tsupport χ, κ q = 1 := by
  change tsupport χ ⊆ {q | κ q = 1}
  apply closure_minimal _ (isClosed_eq hκ continuous_const)
  intro q hq
  have hqO : q ∈ O := hSupp (subset_tsupport χ hq)
  have hRad : A < r q := by
    by_contra! h
    exact hq ((hχRead q hqO).trans (physical_end_cutoffs_left hAB h).1)
  exact (hκRead q hqO).trans (physical_end_cutoffs_right hab (hNest.trans hRad.le)).1

/-- Disjoint original open ends with a radial plateau in each give a
smooth squared localization in the original quotient. The interior
multiplier has compact support and the end support stays in its own chart. -/
theorem exists_actual_squared_end_partition [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {ι : Type*}
    (I : Finset ι) (O K D : ι → Set (OrbitSurface Γ)) (r : ι → OrbitSurface Γ → ℝ) (A B : ι → ℝ)
    (hOpen : ∀ i ∈ I, IsOpen (O i)) (hClosed : ∀ i ∈ I, IsClosed (K i))
    (hKO : ∀ i ∈ I, K i ⊆ O i) (hDO : ∀ i ∈ I, D i ⊆ O i)
    (hDisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (O i) (O j))
    (hA : ∀ i ∈ I, ∀ q ∈ O i, q ∉ K i → r i q ≤ A i)
    (hB : ∀ i ∈ I, ∀ q ∈ D i, B i ≤ r i q) (hAB : ∀ i ∈ I, A i < B i)
    (hr : ∀ i ∈ I, ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (r i))
      (actualRadialUpstairsChart Γ (O i)))
    (hCompact : IsCompact (⋃ i ∈ I, D i)ᶜ) :
    ∃ θ : OrbitSurface Γ → ℝ, ∃ χ : ι → OrbitSurface Γ → ℝ,
      Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ i ∈ I, Continuous (χ i) ∧ tsupport (χ i) ⊆ O i ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ i q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet ∧
        (∀ q ∈ O i, χ i q = physicalEndExteriorCutoff (A i) (B i) (r i q)) ∧
        ∀ q ∈ D i, χ i q = 1) ∧
      ∀ q, θ q ^ 2 + ∑ i ∈ I, χ i q ^ 2 = 1 := by
  classical
  let χ (i : ι) : OrbitSurface Γ → ℝ :=
    (O i).piecewise (physicalEndExteriorCutoff (A i) (B i) ∘ r i) (fun _ => 0)
  let ψ (i : ι) : OrbitSurface Γ → ℝ :=
    (O i).piecewise (physicalEndInteriorCutoff (A i) (B i) ∘ r i) (fun _ => 1)
  let θ (q : OrbitSurface Γ) := ∏ i ∈ I, ψ i q
  have hχ (i : ι) (hi : i ∈ I) :
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (χ i)) UpperHalfPlane.upperHalfPlaneSet :=
    contDiffOn_upperLift_piecewise Γ _ _ (hOpen i hi) (hClosed i hi) (hKO i hi) _ (hr i hi) _ _
      (physical_end_cutoffs_contDiff (A i) (B i)).1
      (fun q hq hqK => (physical_end_cutoffs_left (hAB i hi) (hA i hi q hq hqK)).1)
  have hψ (i : ι) (hi : i ∈ I) :
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (ψ i)) UpperHalfPlane.upperHalfPlaneSet :=
    contDiffOn_upperLift_piecewise Γ _ _ (hOpen i hi) (hClosed i hi) (hKO i hi) _ (hr i hi) _ _
      (physical_end_cutoffs_contDiff (A i) (B i)).2
      (fun q hq hqK => (physical_end_cutoffs_left (hAB i hi) (hA i hi q hq hqK)).2)
  have hθ : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ θ) UpperHalfPlane.upperHalfPlaneSet := by
    suffices hProd : ∀ J : Finset ι, J ⊆ I → ContDiffOn ℝ ∞
        (fun z => ∏ i ∈ J, actualRadialUpperLift Γ (ψ i) z) UpperHalfPlane.upperHalfPlaneSet by
      apply (hProd I (fun _ h => h)).congr
      intro z hz
      have hz' : 0 < z.im := hz
      simp only [actualRadialUpperLift,dite_eq_left hz',θ]
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simpa using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℂ => (1 : ℝ)) _)
    | @insert i J hi hJ =>
      intro hSub
      simp only [Finset.prod_insert hi]
      exact (hψ i (hSub (Finset.mem_insert_self i J))).mul
        (hJ (fun j hj => hSub (Finset.mem_insert_of_mem hj)))
  have hχInside i (q : OrbitSurface Γ) (hq : q ∈ O i) :
      χ i q = physicalEndExteriorCutoff (A i) (B i) (r i q) := by
    unfold χ
    exact piecewise_eq_of_mem (O i) _ _ hq
  have hψInside i (q : OrbitSurface Γ) (hq : q ∈ O i) :
      ψ i q = physicalEndInteriorCutoff (A i) (B i) (r i q) := by
    unfold ψ
    exact piecewise_eq_of_mem (O i) _ _ hq
  have hχOutside i (q : OrbitSurface Γ) (hq : q ∉ O i) : χ i q = 0 :=
    piecewise_eq_of_notMem (O i) _ _ hq
  have hψOutside i (q : OrbitSurface Γ) (hq : q ∉ O i) : ψ i q = 1 :=
    piecewise_eq_of_notMem (O i) _ _ hq
  have hPlateau i (hi : i ∈ I) q (hq : q ∈ D i) : χ i q = 1 ∧ ψ i q = 0 := by
    rw [hχInside i q (hDO i hi hq),hψInside i q (hDO i hi hq)]
    exact physical_end_cutoffs_right (hAB i hi) (hB i hi q hq)
  have hSupportθ : support θ ⊆ (⋃ i ∈ I, D i)ᶜ := by
    intro q hq
    simp only [mem_compl_iff,mem_iUnion,not_exists]
    intro i hi hD
    exact hq (Finset.prod_eq_zero hi (hPlateau i hi q hD).2)
  have hTSθ : tsupport θ ⊆ (⋃ i ∈ I, D i)ᶜ :=
    closure_minimal hSupportθ hCompact.isClosed
  refine ⟨θ,χ,continuous_of_upperLift Γ hθ,
    hCompact.of_isClosed_subset (isClosed_tsupport θ) hTSθ,
    contDiffOn_complexLift_of_upperLift Γ hθ,?_,?_⟩
  · intro i hi
    have hSupport : support (χ i) ⊆ K i := by
      intro q hq
      by_contra hn
      by_cases hOq : q ∈ O i
      · exact hq ((hχInside i q hOq).trans
          (physical_end_cutoffs_left (hAB i hi) (hA i hi q hOq hn)).1)
      · exact hq (hχOutside i q hOq)
    exact ⟨continuous_of_upperLift Γ (hχ i hi),
      (closure_minimal hSupport (hClosed i hi)).trans (hKO i hi),
      contDiffOn_complexLift_of_upperLift Γ (hχ i hi),hχInside i,
      fun q hq => (hPlateau i hi q hq).1⟩
  · intro q
    have hSum (i : ι) : χ i q ^ 2 + ψ i q ^ 2 = 1 := by
      by_cases hq : q ∈ O i
      · rw [hχInside i q hq,hψInside i q hq]
        exact physical_end_cutoffs_sq_add _ _ _
      · rw [hχOutside i q hq,hψOutside i q hq]
        norm_num
    apply physical_disjoint_end_square_partition I (fun i => ψ i q) (fun i => χ i q)
      (fun i _ => hSum i)
    · intro i hi hz
      by_cases hq : q ∈ O i
      · have hZ := hSum i
        rw [hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_add] at hZ
        have hNonneg : 0 ≤ ψ i q := by
          rw [hψInside i q hq]
          exact physical_end_interior_cutoff_nonneg _ _ _
        exact (sq_eq_sq₀ hNonneg zero_le_one).mp (by simpa using hZ)
      · exact hψOutside i q hq
    · intro i hi j hj hij
      by_cases hq : q ∈ O i
      · exact Or.inr (hχOutside j q fun hqj =>
          (Set.disjoint_left.mp (hDisj i hi j hj hij)) hq hqj)
      · exact Or.inl (hχOutside i q hq)

end WP.V5.Spectral.SchulzeExact
