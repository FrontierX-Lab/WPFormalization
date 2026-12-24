import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.AxisIntersection.Axial

/-! Physical lengths of finitely many actual marked geodesics stay in
strict windows in an open neighborhood of the same Fricke representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibres
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- The original translation length of an axial PSL element varies in
an open length window. The SL trace formula computes its actual metric
infimum, and the SL to PSL projection sends opens to opens. -/
theorem isOpen_axial_waist_length_window (I : Set ℝ) (hI : IsOpen I) :
    IsOpen {a : PSL2 | IsAxial a ∧ pslWaistLength a ∈ I} := by
  let U : Set SL(2,ℝ) := {A | 2 < |Matrix.trace A.val|}
  let q (A : SL(2,ℝ)) := |Matrix.trace A.val| / 2
  let w (A : SL(2,ℝ)) := 2 * Real.arcosh (q A)
  have hTrace : Continuous (fun A : SL(2,ℝ) => |Matrix.trace A.val|) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).matrix_trace.abs
  have hU : IsOpen U := isOpen_lt continuous_const hTrace
  have hq : ContinuousOn q U := (hTrace.div_const (2 : ℝ)).continuousOn
  have hMaps : MapsTo q U (Ici (1 : ℝ)) := by
    intro A hA
    change (1 : ℝ) ≤ |Matrix.trace A.val| / 2
    have hh : 2 < |Matrix.trace A.val| := hA
    linarith
  have hw : ContinuousOn w U :=
    continuousOn_const.mul (Real.continuousOn_arcosh.comp hq hMaps)
  have he (A : SL(2,ℝ)) (hA : A ∈ U) : pslWaistLength (A : PSL2) = w A := by
    change translationLength A = w A
    exact translationLength_eq_arcosh A hA
  have hImage : ((↑) : SL(2,ℝ) → PSL2) '' (U ∩ w ⁻¹' I) =
      {a : PSL2 | IsAxial a ∧ pslWaistLength a ∈ I} := by
    ext a
    constructor
    · rintro ⟨A,⟨hA,hWI⟩,rfl⟩
      exact ⟨(isAxial_mk_iff A).mpr hA,(he A hA).symm ▸ hWI⟩
    · rintro ⟨ha,hL⟩
      obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
      have hA : A ∈ U := (isAxial_mk_iff A).mp ha
      refine ⟨A,⟨hA,?_⟩,rfl⟩
      change w A ∈ I
      rwa [← he A hA]
  rw [← hImage]
  exact QuotientGroup.isOpenMap_coe _ (hw.isOpen_inter_preimage hU hI)

/-- A whole finite marked tuple retains any chosen strict physical-length
windows on the original varying-boundary Fricke space. -/
theorem isOpen_actual_fricke_length_windows
    {R : CofiniteSurfaceGroup} {n r : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    (a : Fin r → Deck R.val) (I : Fin r → Set ℝ) (hI : ∀ i, IsOpen (I i)) :
    IsOpen {ρ : TotalRepresentation S Z | ∀ i, IsAxial (ρ.val.2.hom (a i)) ∧
      pslWaistLength (ρ.val.2.hom (a i)) ∈ I i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_axial_waist_length_window (I i) (hI i)).preimage (continuous_total_holonomy_eval S Z (a i))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
