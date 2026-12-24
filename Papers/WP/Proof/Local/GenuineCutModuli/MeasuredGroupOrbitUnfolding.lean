import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldCoveringIntegral

/-! Orbifold integration on an actual countable marking quotient can be
computed on the marked space with a normalized orbit weight. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {K X Q : Type*} [Group K] [Countable K] [MulAction K X]
  [MeasurableSpace X] [MeasurableSpace Q]

/-- The genuine atlas unfolds the whole marking group with its isotropy
multiplicity when the subgroup quotient is the marked space itself. -/
theorem measuredOrbitCharts_lintegral_group_sum
    (μ : Measure X) (ν : Measure Q) (π : X → Q) (σ : Q → X)
    (hπ : Measurable π) (hσ : Measurable σ) (hRight : Function.RightInverse σ π)
    (hOrbit : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (C : MeasuredOrbitCharts K μ π ν) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, ∑' g : K, f (g • σ q) ∂ν) = ∫⁻ x, f x ∂μ := by
  classical
  let H : Subgroup K := ⊥
  have hH (a : H) : (a : K) = 1 := Subgroup.mem_bot.mp a.property
  let e : K ⧸ H ≃ K := Equiv.ofBijective (fun c : K ⧸ H => c.out⁻¹) (by
    constructor
    · intro a b h
      have he := congrArg (QuotientGroup.mk (s := H)) (inv_injective h)
      simpa only [Quotient.out_eq] using he
    · intro a
      let c : K ⧸ H := QuotientGroup.mk a⁻¹
      have hc : QuotientGroup.mk (s := H) c.out = QuotientGroup.mk a⁻¹ :=
        Quotient.out_eq c
      have he : c.out⁻¹ * a⁻¹ = 1 := hH ⟨_,QuotientGroup.eq.mp hc⟩
      have he' : c.out⁻¹ = a := mul_right_cancel (he.trans (mul_inv_cancel a).symm)
      exact ⟨c,he'⟩)
  let D : MeasuredOrbitCharts H μ (id : X → X) μ :=
    { domain := fun _ => univ
      stabilizer := fun _ => ⊥
      finite := fun _ => inferInstance
      measurable_domain := fun _ => MeasurableSet.univ
      measurable_image := fun _ => by simp
      invariant := fun _ a => by
        have ha : ((a : H) : K) = 1 := hH a
        change (fun x : X => ((a : H) : K) • x) '' univ = univ
        simp only [ha,one_smul, image_id']
      separated := fun _ a ha => by
        have he : a = 1 := Subtype.ext (hH a)
        exact (ha (he ▸ (Subgroup.one_mem (⊥ : Subgroup H)))).elim
      cover := by
        apply eq_univ_of_forall
        intro x
        exact mem_iUnion.mpr ⟨0,x,mem_univ _,rfl⟩
      measure_eq := fun _ => by simp }
  have hId (x y : X) : id x = id y ↔ ∃ h : H, h • x = y := by
    constructor
    · intro h
      exact ⟨1,(one_smul H x).trans h⟩
    · rintro ⟨a,ha⟩
      simpa only [id_eq,Subgroup.smul_def,hH a,one_smul] using ha
  have h := (orbifoldCover_lintegral μ ν μ H π id π σ
    hπ measurable_id hπ hσ hRight (fun _ => rfl) hOrbit hId hPres C D f hf).2
  simp only [id_eq] at h
  rw [← h]
  apply lintegral_congr
  intro q
  exact (e.tsum_eq (fun g : K => f (g • σ q))).symm

omit [Countable K] in
/-- A chart-normalized nonnegative weight on the actual marked space has
total weight one on every full orbit, with each acting element counted. -/
theorem exists_measurable_orbit_weight
    (μ : Measure X) (ν : Measure Q) (π : X → Q) (hπ : Measurable π)
    (hOrbit : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (C : MeasuredOrbitCharts K μ π ν) :
    ∃ w : X → ℝ≥0∞, Measurable w ∧ ∀ x, (∑' g : K, w (g • x)) = 1 := by
  classical
  let V (i : ℕ) := π '' C.domain i
  have hV (i : ℕ) : MeasurableSet (V i) := C.measurable_image i
  have hCover (q : Q) : ∃ i, q ∈ V i :=
    mem_iUnion.mp (eq_univ_iff_forall.mp C.cover q)
  let B (i : ℕ) := V i \ ⋃ j : Fin i, V j.val
  have hB (i : ℕ) : MeasurableSet (B i) :=
    (hV i).diff (MeasurableSet.iUnion fun j : Fin i => hV j.val)
  have hIndex (q : Q) (i : ℕ) : q ∈ B i ↔ Nat.find (hCover q) = i := by
    constructor
    · rintro ⟨hMem,hPrior⟩
      have hi := Nat.find_min' (hCover q) hMem
      apply le_antisymm hi
      by_contra! h
      exact hPrior (mem_iUnion.mpr ⟨⟨Nat.find (hCover q),h⟩,Nat.find_spec (hCover q)⟩)
    · intro hi
      refine ⟨hi ▸ Nat.find_spec (hCover q),?_⟩
      intro hPrior
      obtain ⟨j,hj⟩ := mem_iUnion.mp hPrior
      exact Nat.find_min (hCover q) (hi.symm ▸ j.isLt) hj
  let A (i : ℕ) := C.domain i ∩ π ⁻¹' B i
  have hA (i : ℕ) : MeasurableSet (A i) := (C.measurable_domain i).inter ((hB i).preimage hπ)
  let a (i : ℕ) : ℝ≥0∞ := (Nat.card (C.stabilizer i) : ℝ≥0∞)⁻¹
  let w (x : X) := ∑' i : ℕ, a i * (A i).indicator (1 : X → ℝ≥0∞) x
  refine ⟨w,Measurable.tsum fun i => measurable_const.mul (measurable_const.indicator (hA i)),?_⟩
  intro x
  let i := Nat.find (hCover (π x))
  have hx : π x ∈ B i := (hIndex (π x) i).mpr rfl
  have hMove (g : K) : π (g • x) = π x := ((hOrbit x (g • x)).mpr ⟨g,rfl⟩).symm
  have he (g : K) : w (g • x) = a i * (C.domain i).indicator (1 : X → ℝ≥0∞) (g • x) := by
    unfold w
    rw [tsum_eq_single i]
    · unfold A
      simp only [indicator_apply,mem_inter_iff,mem_preimage,hMove g,hx,and_true]
    · intro j hj
      have h' : g • x ∉ A j := fun h => hj ((hIndex (π x) j).mp (hMove g ▸ h.2)).symm
      rw [indicator_of_notMem h',mul_zero]
  have hTranslate (g : K) : (C.domain i).indicator (1 : X → ℝ≥0∞) (g • x) =
      ((fun y : X => g⁻¹ • y) '' C.domain i).indicator (1 : X → ℝ≥0∞) x := by
    have h : g • x ∈ C.domain i ↔ x ∈ (fun y : X => g⁻¹ • y) '' C.domain i := by
      constructor
      · intro hx'
        exact ⟨g • x,hx',inv_smul_smul g x⟩
      · rintro ⟨y,hy,hEq⟩
        change g⁻¹ • y = x at hEq
        rw [← hEq,smul_inv_smul]
        exact hy
    simp only [indicator_apply,Pi.one_apply,h]
  let : Finite (C.stabilizer i) := C.finite i
  have hCount := orbitChart_translateCount π hOrbit (C.domain i) (C.stabilizer i)
    (C.invariant i) (C.separated i) hx.1
  change (∑' g : K, ((fun y : X => g • y) '' C.domain i).indicator (1 : X → ℝ≥0∞) x) =
    Nat.card (C.stabilizer i) at hCount
  have hReindex :
      (∑' g : K, ((fun y : X => g⁻¹ • y) '' C.domain i).indicator (1 : X → ℝ≥0∞) x) =
      ∑' g : K, ((fun y : X => g • y) '' C.domain i).indicator (1 : X → ℝ≥0∞) x :=
    (Equiv.inv K).tsum_eq
      (fun g => ((fun y : X => g • y) '' C.domain i).indicator (1 : X → ℝ≥0∞) x)
  simp_rw [he,hTranslate]
  rw [ENNReal.tsum_mul_left,hReindex,hCount]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.card_pos (α := C.stabilizer i)).ne')
    (ENNReal.natCast_ne_top _)

/-- A normalized actual orbit weight computes the full quotient integral
of any nonnegative Borel test. -/
theorem measuredOrbitCharts_lintegral_of_weight
    (μ : Measure X) (ν : Measure Q) (π : X → Q) (σ : Q → X)
    (hπ : Measurable π) (hσ : Measurable σ) (hRight : Function.RightInverse σ π)
    (hOrbit : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (C : MeasuredOrbitCharts K μ π ν) (w : X → ℝ≥0∞) (hw : Measurable w)
    (hWeight : ∀ x, (∑' g : K, w (g • x)) = 1)
    (f : Q → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q ∂ν) = ∫⁻ x, f (π x) * w x ∂μ := by
  rw [← measuredOrbitCharts_lintegral_group_sum μ ν π σ hπ hσ hRight hOrbit hPres C
    (fun x => f (π x) * w x) (hf.comp hπ |>.mul hw)]
  apply lintegral_congr
  intro q
  have hF (g : K) : π (g • σ q) = q :=
    (((hOrbit (σ q) (g • σ q)).mpr ⟨g,rfl⟩).symm).trans (hRight q)
  simp_rw [hF,ENNReal.tsum_mul_left,hWeight,mul_one]

end WP.V5.BoundaryRelabelProposal
