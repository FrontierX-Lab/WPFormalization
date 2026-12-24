import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsResidualLowerCount
import Papers.WP.Proof.Spectral.Cusps.ShortPantsExactCutoffSpaces
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualCuspGraphCount
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity

/-! The original short-pants cutoff gives the full positive count
directly from the actual weak form and its genuine essential threshold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open GlobalFactory MarkedCut RegionCompletion
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.FermiCollar.ApprovedClassical WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd hf in
private theorem short_pants_type_at_factory_lift
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hQ : let Q := OriginalBD.borderedGeometry Δ F z hz hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1) :
    let v := factoryVertex Δ F z hz
    let Q := OriginalBD.borderedGeometry Δ F (GlobalFactory.lift Δ F v) (lift_mem Δ F v) hf hs hd
    Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1 := by
  let v := factoryVertex Δ F z hz
  let z' := GlobalFactory.lift Δ F v
  let hz' := lift_mem Δ F v
  let Q := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let Q' := OriginalBD.borderedGeometry Δ F z' hz' hf hs hd
  change Q'.genus = 0 ∧ Q'.cusps = 2 ∧ Q'.boundaries = 1
  have himage : ambientComponentImage Δ F z = ambientComponentImage Δ F z' :=
    factory_image_eq Δ F z hz
  have hCusp : Q.cusps = Q'.cusps := component_cusp_card_of_sameImage Δ F F z z' hz himage
  let e := (factoryPointTransport Δ F z hz).toHomeomorph.subtype
    (factoryPointTransport_boundary Δ F z hz)
  have hBoundary : Q.boundaries = Q'.boundaries := by
    exact Nat.card_congr (WP.Topology.FiniteCircleComponents.homeomorphComponents e)
  have hArea (w : ℍ) (hw : w ∈ cutOpen Δ F) :
      (OriginalBD.borderedGeometry Δ F w hw hf hs hd).surface.area univ =
        OrbitSurface.area Δ (ambientComponentImage Δ F w) := by
    have hmp := actual_closed_cut_measurePreserving Δ F w hw
    have h := congrArg (fun ν => ν univ) hmp.map_eq
    rw [Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    exact h
  have hAreaEq : Q.surface.area univ = Q'.surface.area univ :=
    (hArea z hz).trans ((congrArg (OrbitSurface.area Δ) himage).trans (hArea z' hz').symm)
  rw [Q.gauss_bonnet, Q'.gauss_bonnet] at hAreaEq
  have hReal := congrArg ENNReal.toReal hAreaEq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hReal
  have hEuler : Q.negativeEuler = Q'.negativeEuler := by
    exact_mod_cast mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity) hReal
  have hOld := Q.euler_eq
  have hNew := Q'.euler_eq
  change Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1 at hQ
  exact ⟨by omega, hCusp.symm.trans hQ.2.1, hBoundary.symm.trans hQ.2.2⟩

/-- The actual inclusive count at six times the waist threshold, with
the literal multiplicities of the complete Laplacian. -/
theorem actual_short_pants_positive_count_ge_of_type
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (L : ℝ) (hL : 0 < L) (hShort : L ≤ 1 / 48)
    (hLength : ∀ c ∈ F, Classes.length Δ c ≤ L)
    (hType : ∀ i, let Q := OriginalBD.borderedGeometry Δ F (z i) (hz i) hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i)))
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ)) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Δ hG {x | x.val ≤ 6*L} := by
  classical
  by_cases hk : 0 < k
  · let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := ⟨lt_top_iff_ne_top.mpr hf⟩
    let v (i : Fin k) := factoryVertex Δ F (z i) (hz i)
    have hInj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have heq : ambientComponentImage Δ F (z i) = ambientComponentImage Δ F (z j) := by
        rw [factory_image_eq Δ F (z i) (hz i), factory_image_eq Δ F (z j) (hz j)]
        exact congrArg (componentImage Δ F) hij
      have hpi : OrbitSurface.projection Δ (z i) ∈ ambientComponentImage Δ F (z i) :=
        ⟨z i, mem_cutComponent Δ F (z i) (hz i), rfl⟩
      have hpj : OrbitSurface.projection Δ (z i) ∈ ambientComponentImage Δ F (z j) := heq ▸ hpi
      exact Set.disjoint_left.mp (hDisj hne) hpi hpj
    obtain ⟨_c, _hFront, _hExact, _hMass, _hm, _W, V, _hW, _hWF, _hRank, hFin, hDim,
      hVW, hPerp, hEnergy⟩ := original_short_pants_exact_cutoffs_and_spaces Δ hf F hs hd
        v hInj L hL.le hShort hLength (fun i => short_pants_type_at_factory_lift Δ hf F hs hd
          (z i) (hz i) (hType i))
    let i₀ : Fin k := ⟨0,hk⟩
    have hcusps : Nat.card (ParabolicCuspClass (pieceGroup Δ F (z i₀))) = 2 :=
      (hType i₀).2.1
    have hExists : Nonempty (ParabolicCuspClass (pieceGroup Δ F (z i₀))) := by
      by_contra hn
      let : IsEmpty (ParabolicCuspClass (pieceGroup Δ F (z i₀))) := not_nonempty_iff.mp hn
      simp at hcusps
    let p := finiteCutCuspClassMap Δ F (z i₀) (hz i₀) hExists.some
    have hnc := actual_surface_noncompact_of_cusp_class Δ p
    have hGraph : ActualOperator.closedDifferentialGraph_singleValued Δ = hG :=
      Subsingleton.elim _ _
    rw [hGraph] at hPerp hEnergy
    let A := ActualOperator.laplacian Δ hG
    have hEss : essentialRealSpectrum A ∩ Iio (1/4 : ℝ) = ∅ := by
      rw [(ActualOperator.finite_area_noncompact_spectrum Δ hG hnc).2.1,Ici_inter_Iio,Ico_self]
    have ht : 6*L < 1/4 := by linarith
    rw [WP.V5.Stage1.PointPrefix.actual_lowEnergy_prefix_eq_point Δ hG (6*L) ht]
    refine (by exact_mod_cast hDim : ((k-1:ℕ):ℝ≥0∞) ≤ (Module.finrank ℂ V : ℝ≥0∞)).trans ?_
    exact actual_complete_form_minmax Δ hG (ActualOperator.laplacian_selfAdjoint Δ hG)
      (ActualOperator.laplacian_nonnegative Δ hG) (1/4) (by norm_num) hEss V hFin hPerp
      (6*L) (by positivity) ht (fun f hf => hEnergy f (hVW hf))
  · have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
    simp [hk']

end WP.V5.Spectral.ShortPantsResidual
