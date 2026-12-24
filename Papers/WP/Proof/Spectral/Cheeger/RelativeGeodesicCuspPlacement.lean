import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspMotion

/-! The peripheral motion for the horocyclic case of Step 4. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Move a finite ordered family of actual horocycles deeper into one embedded cusp,
keeping different heights disjoint throughout. The real parameter is the unwrapped
coordinate in the actual cusp frame. The ambient motion is compactly supported for
each finite displacement. -/
theorem exists_ambient_horocycle_push
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heQuarter : e < 1 / 4)
    (hInside : cuspClassRegionAt Γ e c ⊆ interior (imageDomain Γ C))
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.map t.val (actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-height i, cuspClassShift Γ c * (phase i + orient i * s))) =
        actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-(height i + d * Real.smoothTransition t.val),
            cuspClassShift Γ c * (phase i + orient i * s)) := by
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  have hForm := cuspClassFrame_form Γ c
  have hq : q ≠ 0 := cuspClassShift_ne_zero Γ c
  let h := fun (i : Fin n) (t : ℝ) => height i + d * Real.smoothTransition t
  let x := fun (i : Fin n) (s : ℝ) => phase i + orient i * s
  let raw := fun (i : Fin n) (p : ℝ × ℝ) => ambientCuspUpper 0 (-h i p.1, q * x i p.2)
  have hRaw (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (raw i p : ℂ)) := by
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => q * x i p.2) := by
      dsimp [x]
      fun_prop
    have hHeight : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h i p.1) :=
      contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst))
    convert Complex.equivRealProdCLM.symm.contDiff.comp
      (hx.prodMk (Real.contDiff_exp.comp hHeight)) using 1
    ext p : 1
    apply Complex.ext <;> simp [raw, ambientCuspUpper, Complex.equivRealProdCLM_symm_apply,
      -Complex.ofReal_exp]
  have hSmooth (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((P • raw i p : ℍ) : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_moebius_curve P (hRaw i).contDiffAt
  let L : Fin n → C(ℝ × ℝ, ℍ) := fun i =>
    ⟨fun p => P • raw i p, UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (hSmooth i).continuous⟩
  have hRegular (i : Fin n) (t s : ℝ) : deriv (fun u => (L i (t, u) : ℂ)) s ≠ 0 := by
    change deriv (fun u => ((P • raw i (t, u) : ℍ) : ℂ)) s ≠ 0
    have hR : ContDiff ℝ (⊤ : ℕ∞) (fun u => (raw i (t, u) : ℂ)) :=
      (hRaw i).comp (contDiff_const.prodMk contDiff_id)
    apply deriv_ne_zero_moebius_curve P hR.contDiffAt
    intro hz
    have hR' := (hR.differentiable (by simp)).differentiableAt.hasDerivAt (x := s)
    rw [hz] at hR'
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hR'
    rw [map_zero] at hRe
    have hX : HasDerivAt (fun u => q * x i u) (q * orient i) s := by
      simpa only [x, mul_one, id_eq] using
        ((((hasDerivAt_id s).const_mul (orient i)).const_add (phase i)).const_mul q)
    have heq : q * orient i = 0 := hX.unique hRe
    exact (mul_ne_zero hq (by rcases hOrient i with hi | hi <;> rw [hi] <;> norm_num)) heq
  let E := AddCircle.homeomorphAddCircle (1 : ℝ) q (by norm_num) hq
  let coord := fun (i : Fin n) (t s : ℝ) => (E (x i s : AddCircle (1 : ℝ)), h i t)
  have hCoord (i : Fin n) (t s : ℝ) :
      OrbitSurface.projection Γ (L i (t, s)) =
        actualCylinderInclusion Γ γ.val P q hForm (coord i t s) := by
    change actualAmbientCuspMap Γ P 0 (-h i t, q * x i s) = _
    rw [actualAmbientCuspMap_eq_cylinder Γ γ.val P q hForm]
    simp [coord, E, mul_comm]
  have hHeight (i : Fin n) (t : ℝ) : cuspCutHeight q e < h i t :=
    (hHigh i).trans_le (le_add_of_nonneg_right
      (mul_nonneg hd (Real.smoothTransition.nonneg t)))
  have hQuarter (i : Fin n) (t : ℝ) : cuspCutHeight q (1 / 4) < h i t :=
    (cuspCutHeight_strictAnti q hq he heQuarter).trans (hHeight i t)
  have hMem (i : Fin n) (t s : ℝ) :
      OrbitSurface.projection Γ (L i (t, s)) ∈ cuspClassRegionAt Γ e c := by
    rw [cuspClassRegionAt_representative, hCoord]
    exact (actualCylinderInclusion_mem_cuspRegion_iff Γ γ.val γ.property P q hForm
      hq e he heQuarter.le _ (hQuarter i t)).mpr (hHeight i t)
  have hEq {i j : Fin n} {t s u : ℝ}
      (hp : OrbitSurface.projection Γ (L i (t, s)) =
        OrbitSurface.projection Γ (L j (t, u))) : coord i t s = coord j t u := by
    let a := min (h i t) (h j t)
    let b := max (h i t) (h j t)
    have ha : cuspCutHeight q (1 / 4) < a := lt_min (hQuarter i t) (hQuarter j t)
    let p : AddCircle q × Icc a b :=
      ((coord i t s).1, ⟨h i t, min_le_left _ _, le_max_left _ _⟩)
    let r : AddCircle q × Icc a b :=
      ((coord j t u).1, ⟨h j t, min_le_right _ _, le_max_right _ _⟩)
    rw [hCoord, hCoord] at hp
    have heq : p = r :=
      (actualCuspBand_isClosedEmbedding Γ γ.val γ.property P q hForm hq a b ha).injective hp
    exact congrArg (fun v : AddCircle q × Icc a b => (v.1, v.2.val)) heq
  have hPeriodic (i : Fin n) (t : ℝ) :
      Function.Periodic (fun s => OrbitSurface.projection Γ (L i (t, s))) 1 := by
    intro s
    change OrbitSurface.projection Γ (L i (t, s + 1)) =
      OrbitSurface.projection Γ (L i (t, s))
    rw [hCoord, hCoord]
    have hs : ((s + 1 : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) :=
      AddCircle.coe_add_period 1 s
    have hx : (x i (s + 1) : AddCircle (1 : ℝ)) = (x i s : AddCircle (1 : ℝ)) := by
      simp only [x, AddCircle.coe_add]
      rcases hOrient i with hi | hi
      · simpa only [hi, one_mul, ← AddCircle.coe_add] using
          congrArg ((phase i : AddCircle (1 : ℝ)) + ·) hs
      · rw [hi, neg_one_mul, neg_one_mul, AddCircle.coe_neg, AddCircle.coe_neg, hs]
    simp only [coord, hx]
  have hInj (i : Fin n) (t : ℝ) :
      InjOn (fun s => OrbitSurface.projection Γ (L i (t, s))) (Ico 0 1) := by
    intro s hs u hu hsu
    have hx := E.injective (congrArg Prod.fst (hEq hsu))
    change (x i s : AddCircle (1 : ℝ)) = (x i u : AddCircle (1 : ℝ)) at hx
    simp only [x, AddCircle.coe_add] at hx
    have hz := add_left_cancel hx
    rcases hOrient i with hi | hi
    · simpa only [hi, one_mul] using (show orient i * s = orient i * u from
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
          (by simpa [hi] using hs) (by simpa [hi] using hu)).mp hz)
    · rw [hi, neg_one_mul, neg_one_mul, AddCircle.coe_neg, AddCircle.coe_neg] at hz
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        (by simpa using hs) (by simpa using hu)).mp (neg_injective hz)
  have hDisjoint (t : ℝ) : Pairwise (fun (i j : Fin n) => Disjoint
      (range (fun s => OrbitSurface.projection Γ (L i (t, s))))
      (range (fun s => OrbitSurface.projection Γ (L j (t, s))))) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨s, rfl⟩ ⟨u, hh⟩
    exact hij (hDistinct (add_right_cancel (congrArg Prod.snd (hEq hh.symm))))
  obtain ⟨A, hFixed, hAction⟩ := hExtend _ (isOpen_cuspClassRegionAt Γ e c) hInside L
    hSmooth hRegular hPeriodic hInj hDisjoint hMem
    (fun i t s ht => by
      change P • ambientCuspUpper 0 (-h i t, _) = P • ambientCuspUpper 0 (-h i 0, _)
      rw [show h i t = h i 0 by
        simp [h, Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]])
    (fun i t s ht => by
      change P • ambientCuspUpper 0 (-h i t, _) = P • ambientCuspUpper 0 (-h i 1, _)
      rw [show h i t = h i 1 by
        simp [h, Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]])
  refine ⟨A, hFixed, ?_⟩
  intro i t s
  simpa only [L, raw, h, x, ContinuousMap.coe_mk, Real.smoothTransition.zero,
    mul_zero, add_zero, actualAmbientCuspMap] using hAction i t s

end WP.Spectral.RelativeGeodesic

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "depth" => finiteCutCuspDepth Δ F z hz / 2

/-- On the original cut piece, push already positioned peripheral horocycles
with compact support in their own cusp. The common shift preserves their order. -/
theorem finiteCut_cusp_ambient_horocycle_push
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heDepth : e ≤ depth)
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.map t.val (actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-height i, cuspClassShift Γ c * (phase i + orient i * s))) =
        actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-(height i + d * Real.smoothTransition t.val),
            cuspClassShift Γ c * (phase i + orient i * s)) := by
  have hDepth := finiteCutCuspDepth_lt_quarter Δ F z hz
  have hInside : cuspClassRegionAt Γ e c ⊆ componentOrbitImage Δ F z := by
    apply Subset.trans _ (finiteCut_closed_cusp_inside Δ F z hz c)
    refine Subset.trans ?_ subset_closure
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy.trans_le (mul_le_mul_of_nonneg_left heDepth (by norm_num)), rfl⟩
  rw [componentOrbitImage_eq_domain_interior Δ F z hz] at hInside
  exact exists_ambient_horocycle_push Γ hExtend c e he (by linarith) hInside
    height phase orient hDistinct hHigh hOrient d hd

/-- The cusp push moves the original lifted horocycle to the literal higher
one with the same longitudinal parameter at every time. -/
theorem finiteCut_cusp_ambient_horocycle_push_with_lifts
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heDepth : e ≤ depth)
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    let lift (a : ℝ) (i : Fin n) (s : ℝ) := cuspClassFrame Γ c •
      ambientCuspUpper 0 (-(height i + a), cuspClassShift Γ c * (phase i + orient i * s))
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      (∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, lift 0 i s) = lift (d * Real.smoothTransition t.val) i s) := by
  exact finiteCut_cusp_ambient_horocycle_push_with_lifts_proved Δ F z hz c e he heDepth
    height phase orient hDistinct hHigh hOrient d hd

/-- Closed shrinking cusp tails are valid exceptional neighborhoods for the
side limit: their intersection on the actual finite-cut piece has zero area. -/
theorem finiteCut_shrinking_cusps_null (c : ParabolicCuspClass Γ)
    (e : ℕ → ℝ) (he : ∀ k, 0 < e k ∧ e k ≤ depth)
    (hAnti : Antitone e) (hZero : Tendsto e atTop (𝓝 0)) :
    let U (k : ℕ) : Set (Space Γ C) :=
      Subtype.val ⁻¹' closure (cuspClassRegionAt Γ (e k) c)
    Antitone U ∧ (∀ k, IsClosed (U k)) ∧ canonicalArea Γ C (⋂ k, U k) = 0 := by
  let U (k : ℕ) : Set (Space Γ C) :=
    Subtype.val ⁻¹' closure (cuspClassRegionAt Γ (e k) c)
  have hSub (k : ℕ) : closure (cuspClassRegionAt Γ (e k) c) ⊆
      closure (cuspClassRegionAt Γ depth c) := by
    apply closure_mono
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy.trans_le (mul_le_mul_of_nonneg_left (he k).2 (by norm_num)), rfl⟩
  refine ⟨?_, fun _ => isClosed_closure.preimage continuous_subtype_val, ?_⟩
  · intro i j hij
    apply preimage_mono
    apply closure_mono
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy.trans_le (mul_le_mul_of_nonneg_left (hAnti hij) (by norm_num)), rfl⟩
  · have hA (k : ℕ) : canonicalArea Γ C (U k) = ENNReal.ofReal (2 * Real.sinh (e k)) := by
      have hins : closure (cuspClassRegionAt Γ (e k) c) ⊆ imageDomain Γ C := by
        apply (hSub k).trans ((finiteCut_closed_cusp_inside Δ F z hz c).trans ?_)
        rw [componentOrbitImage_eq_domain_interior Δ F z hz]
        exact interior_subset
      change canonicalArea Γ C (Subtype.val ⁻¹' closure (cuspClassRegionAt Γ (e k) c)) = _
      rw [canonicalArea_apply _ _ (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z),
        image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hins]
      have hDepth := finiteCutCuspDepth_lt_quarter Δ F z hz
      exact area_closure_cuspClassRegionAt Γ _ (he k).1 (by linarith [(he k).2]) c
    have hT : Tendsto (fun k => ENNReal.ofReal (2 * Real.sinh (e k))) atTop (𝓝 0) := by
      have hCont : Continuous (fun r : ℝ => (2 : ℝ) * Real.sinh r) := by fun_prop
      have ht : Tendsto (fun k => 2 * Real.sinh (e k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sinh_zero, mul_zero] using
          (hCont.continuousAt (x := (0 : ℝ))).tendsto.comp hZero
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    apply le_antisymm _ bot_le
    exact ge_of_tendsto hT (Filter.Eventually.of_forall fun k =>
      (measure_mono (iInter_subset U k)).trans_eq (hA k))

end WP.Spectral.RelativeGeodesic
