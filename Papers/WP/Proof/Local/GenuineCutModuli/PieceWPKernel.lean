import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The original joint bordered slices provide measurability of the literal
product WP fibre integral on the physical edge-length face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory ProbabilityTheory
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped ENNReal

private theorem measurable_finite_pi
    {T I : Type*} [MeasurableSpace T] [Fintype I]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (ν : (i : I) → T → Measure (V i)) (hν : ∀ i, Measurable (ν i))
    (hFinite : ∀ x i, IsFiniteMeasure (ν i x)) :
    Measurable fun x => Measure.pi (fun i => ν i x) := by
  let _ (x : T) (i : I) : IsFiniteMeasure (ν i x) := hFinite x i
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C := fun E _ =>
    Measurable (fun x => Measure.pi (fun i => ν i x) E))
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
  · simp
  · intro J hJ
    obtain ⟨R, hR, rfl⟩ := hJ
    have hmeas (i : I) : MeasurableSet (R i) := hR i (mem_univ i)
    have hrect (x : T) : Measure.pi (fun i => ν i x) (univ.pi R) = ∏ i, ν i x (R i) :=
      Measure.pi_pi (fun i => ν i x) R
    simp_rw [hrect]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hmeas i)).comp (hν i)
  · intro J hJ hMeas
    have htotal : Measurable fun x => Measure.pi (fun i => ν i x) univ := by
      simp_rw [Measure.pi_univ]
      exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe MeasurableSet.univ).comp (hν i)
    have heq (x : T) : Measure.pi (fun i => ν i x) Jᶜ =
        Measure.pi (fun i => ν i x) univ - Measure.pi (fun i => ν i x) J :=
      measure_compl hJ (measure_ne_top _ _)
    simp_rw [heq]
    exact htotal.sub hMeas
  · intro R hDisj hMeas hInd
    simp_rw [measure_iUnion hDisj hMeas]
    exact Measurable.tsum hInd

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
    {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The original repeated edge-length coordinates enter the joint face by a
measurable map. Their duplication is parameter substitution. -/
theorem measurable_cutLengthFace (c : Fin D.components) :
    Measurable (fun x : PositiveLengths r => cutLengthFace D x c) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro j
  unfold MulticurveCutData.boundaryLengths
  cases h : (Fintype.equivFin (D.Boundary c)).symm j with
  | inl i => exact measurable_const
  | inr e => exact (measurable_pi_apply e.val.1).comp measurable_subtype_coe

/-- The second measurability requirement of the genuine child-cut law,
proved for every Borel test on the original joint physical cut moduli. -/
theorem measurable_pieceWP_lintegral
    (ψ : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (fun x : PositiveLengths r =>
      ∫⁻ Y : PieceTuple (G := G) D x.val, ψ ⟨x, Y⟩ ∂pieceWP (G := G) D x.val) := by
  let T := PositiveLengths r
  let V := fun c : Fin D.components => PieceTotal W0 D st c
  let κ (c : Fin D.components) : Kernel T (V c) :=
    (S.joint _ _ (st c) (zeroSlots D c)).precompose
      (fun x => cutLengthFace D x c) (measurable_cutLengthFace D c)
  let ν (x : T) (c : Fin D.components) :=
    G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  let j (x : T) (c : Fin D.components) (Y : G.Moduli (D.genus c) (D.boundaryCount c)
      (D.boundaryLengths x.val c)) : V c :=
    moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
      (((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y)
  have hj (x : T) (c : Fin D.components) : Measurable (j x c) :=
    (measurable_moduliSlice _ _).comp ((S.typeSource _ _ (st c)).toOriginal _ _).symm.measurable
  have hνfinite (x : T) (c : Fin D.components) : IsFiniteMeasure (ν x c) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) (cutLengthFace D x c).nonnegative)⟩
  have hMap (x : T) (c : Fin D.components) : (ν x c).map (j x c) = κ c x := by
    let C := S.typeSource _ _ (st c)
    let L := cutLengthFace D x c
    let e := C.toOriginal L.val L.nonnegative
    rw [show ν x c = (C.family.measure L.val L.nonnegative).map e from
      (C.measure_map L.val L.nonnegative).symm, Measure.map_map (hj x c) e.measurable]
    have heq : j x c ∘ e = moduliSlice (pieceReference W0 D st c) L := by
      funext y
      change moduliSlice (pieceReference W0 D st c) L (e.symm (e y)) = _
      rw [e.symm_apply_apply]
    rw [heq]
    rfl
  have hκfinite (x : T) (c : Fin D.components) : IsFiniteMeasure (κ c x) := by
    rw [← hMap]
    let _ := hνfinite x c
    infer_instance
  let K : Kernel T (∀ c, V c) :=
    ⟨fun x => Measure.pi (fun c => κ c x),
      measurable_finite_pi (fun c x => κ c x) (fun c => (κ c).measurable) hκfinite⟩
  have hKfinite (x : T) : IsFiniteMeasure (K x) := by
    change IsFiniteMeasure (Measure.pi (fun c => κ c x))
    let _ (c : Fin D.components) := hκfinite x c
    infer_instance
  have hProduct (x : T) : (pieceWP (G := G) D x.val).map
      (fun Y : PieceTuple (G := G) D x.val => fun c => j x c (Y c)) = K x := by
    let _ (c : Fin D.components) : IsFiniteMeasure ((ν x c).map (j x c)) := by
      rw [hMap]
      exact hκfinite x c
    change (Measure.pi (ν x)).map (fun Y c => j x c (Y c)) = Measure.pi (fun c => κ c x)
    rw [Measure.pi_map_pi (fun c => (hj x c).aemeasurable)]
    congr 1
    funext c
    exact hMap x c
  change Measurable[MeasurableSpace.comap (cutModuliToTotal W0 S D st) inferInstance] ψ at hψ
  obtain ⟨ψ', hψ', hFactor⟩ := hψ.exists_eq_measurable_comp
  let ψ'' (p : T × (∀ c, V c)) := ψ' (p.1.val, p.2)
  have hψ'' : Measurable ψ'' :=
    hψ'.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  let sectionMeasure (x : T) := (K x).map (Prod.mk x)
  have hSection : Measurable sectionMeasure := by
    apply Measure.measurable_of_measurable_coe
    intro T₀ hT₀
    simp_rw [sectionMeasure, Measure.map_apply measurable_prodMk_left hT₀]
    exact Kernel.measurable_kernel_prodMk_left_of_finite hT₀ hKfinite
  have hInt : Measurable (fun x : T => ∫⁻ p, ψ'' p ∂sectionMeasure x) :=
    (Measure.measurable_lintegral hψ'').comp hSection
  convert hInt using 1
  funext x
  let read := fun Y : PieceTuple (G := G) D x.val => fun c => j x c (Y c)
  let φ := ψ'' ∘ Prod.mk x
  have hRead : Measurable read := measurable_pi_iff.mpr
    fun c => (hj x c).comp (measurable_pi_apply c)
  have hφ : Measurable φ := hψ''.comp measurable_prodMk_left
  calc
    _ = ∫⁻ Y, φ (read Y) ∂pieceWP (G := G) D x.val := by rw [hFactor]; rfl
    _ = ∫⁻ y, φ y ∂(pieceWP (G := G) D x.val).map read := (lintegral_map hφ hRead).symm
    _ = ∫⁻ y, φ y ∂K x := by rw [hProduct x]
    _ = _ := (lintegral_map hψ'' measurable_prodMk_left).symm

end WP.V5.GenuineChildCut
