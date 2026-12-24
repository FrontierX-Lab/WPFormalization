import Papers.WP.Proof.Geometry.ActualCorePositiveTangentChanges
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Instances.Matrix

noncomputable section
open scoped Topology Manifold ContDiff Bundle
open Set Metric Topology Filter Bundle

namespace WP.Geometry.HyperbolicCusps

/-- The standard determinant form is genuinely continuous and nonzero. -/
def nativeModelCotopForm : (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ :=
  { (PiLp.basisFun 2 ℝ (Fin 2)).det with
    cont := by
      change Continuous (fun v : Fin 2 → EuclideanSpace ℝ (Fin 2) =>
        Matrix.det (fun i j => v j i))
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp (continuous_apply j) }

@[simp] theorem nativeModelCotopForm_basis :
    nativeModelCotopForm (PiLp.basisFun 2 ℝ (Fin 2)) = 1 :=
  Module.Basis.det_self _

theorem nativeModelCotopForm_ne_zero : nativeModelCotopForm ≠ 0 := by
  intro h
  have hh := congrArg
    (fun f : (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ =>
      f (PiLp.basisFun 2 ℝ (Fin 2))) h
  rw [nativeModelCotopForm_basis] at hh
  change (1 : ℝ) = 0 at hh
  exact one_ne_zero hh

theorem nativeModelCotopForm_comp (A : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    nativeModelCotopForm (A ∘ v) = A.det * nativeModelCotopForm v :=
  Module.Basis.det_comp (PiLp.basisFun 2 ℝ (Fin 2)) A.toLinearMap v

abbrev NativeCotopModel := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

/-- Actual top covectors of the actual tangent bundle, with its induced bundle topology. -/
abbrev NativeCotopFiber (p : M) :=
  (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] (Bundle.Trivial M ℝ p)

instance nativeTangentLocalTriv_mem (e : atlas (EuclideanHalfSpace 2) M) :
    MemTrivializationAtlas ((tangentBundleCore (𝓡∂ 2) M).localTriv e) :=
  ⟨⟨e, rfl⟩⟩

/-- The pulled-back determinant form, using the genuine native tangent trivialization. -/
def nativeCotopForm (e : atlas (EuclideanHalfSpace 2) M) (p : M) : NativeCotopFiber p :=
  nativeModelCotopForm.compContinuousLinearMap
    (((tangentBundleCore (𝓡∂ 2) M).localTriv e).continuousLinearMapAt ℝ p)

theorem nativeCotopForm_ne_zero (e : atlas (EuclideanHalfSpace 2) M) (p : M)
    (hp : p ∈ e.val.source) : nativeCotopForm e p ≠ 0 := by
  let t := (tangentBundleCore (𝓡∂ 2) M).localTriv e
  have ht : p ∈ t.baseSet := hp
  let L := t.continuousLinearEquivAt ℝ p ht
  intro h
  have hh := congrArg (fun f : NativeCotopFiber p =>
    f (L.symm ∘ PiLp.basisFun 2 ℝ (Fin 2))) h
  have hv : nativeCotopForm e p (L.symm ∘ PiLp.basisFun 2 ℝ (Fin 2)) = 1 := by
    change nativeModelCotopForm
      (fun i => t.continuousLinearMapAt ℝ p (L.symm (PiLp.basisFun 2 ℝ (Fin 2) i))) = 1
    have heq : (fun i => t.continuousLinearMapAt ℝ p
        (L.symm (PiLp.basisFun 2 ℝ (Fin 2) i))) = PiLp.basisFun 2 ℝ (Fin 2) := by
      funext i
      rw [← t.coe_continuousLinearEquivAt_eq (R := ℝ) ht]
      exact L.apply_symm_apply _
    rw [heq, nativeModelCotopForm_basis]
  rw [hv] at hh
  change (1 : ℝ) = 0 at hh
  exact one_ne_zero hh

theorem nativeCotopForm_change (e f : atlas (EuclideanHalfSpace 2) M) (p : M)
    (hp : p ∈ e.val.source ∩ f.val.source) :
    nativeCotopForm f p =
      ((tangentBundleCore (𝓡∂ 2) M).coordChange e f p).det • nativeCotopForm e p := by
  let Z := tangentBundleCore (𝓡∂ 2) M
  have he : p ∈ (Z.localTriv e).baseSet := hp.1
  have hf : p ∈ (Z.localTriv f).baseSet := hp.2
  have hL : (Z.localTriv f).continuousLinearMapAt ℝ p =
      (Z.coordChange e f p).comp ((Z.localTriv e).continuousLinearMapAt ℝ p) := by
    rw [Z.localTriv_continuousLinearMapAt hf, Z.localTriv_continuousLinearMapAt he]
    apply ContinuousLinearMap.ext
    intro v
    exact (Z.coordChange_comp (Z.indexAt p) e f p
      ⟨⟨Z.mem_baseSet_at p, hp.1⟩, hp.2⟩ v).symm
  ext v
  change nativeModelCotopForm (fun i => (Z.localTriv f).continuousLinearMapAt ℝ p (v i)) = _
  rw [hL]
  exact nativeModelCotopForm_comp (Z.coordChange e f p)
    (fun i => (Z.localTriv e).continuousLinearMapAt ℝ p (v i))

/-- The local form is a continuous section in the ACTUAL cotop-bundle topology. -/
theorem nativeCotopForm_continuousOn (e : atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (fun p => TotalSpace.mk' NativeCotopModel p (nativeCotopForm e p))
      e.val.source := by
  let t := (tangentBundleCore (𝓡∂ 2) M).localTriv e
  let r := Bundle.Trivial.trivialization M ℝ
  let : MemTrivializationAtlas r := ⟨rfl⟩
  let d := t.continuousAlternatingMap ℝ (Fin 2) r
  have hb : d.baseSet = e.val.source := by
    change e.val.source ∩ univ = e.val.source
    exact inter_univ _
  have hp : Continuous (fun p : M => (p, nativeModelCotopForm)) :=
    continuous_id.prodMk continuous_const
  have hm : MapsTo (fun p : M => (p, nativeModelCotopForm)) e.val.source d.target := by
    intro p hp'
    rw [d.target_eq, hb]
    exact ⟨hp', mem_univ _⟩
  have hh := d.toOpenPartialHomeomorph.symm.continuousOn.comp hp.continuousOn hm
  apply hh.congr
  intro p _hp
  change TotalSpace.mk' NativeCotopModel p (nativeCotopForm e p) =
    TotalSpace.mk' NativeCotopModel p
      ((r.symmL ℝ p).compContinuousAlternatingMap
        (nativeModelCotopForm.compContinuousLinearMap (t.continuousLinearMapAt ℝ p)))
  apply congrArg (TotalSpace.mk' NativeCotopModel p)
  rw [Bundle.Trivial.symmL_trivialization]
  ext v
  rfl

end WP.Geometry.HyperbolicCusps
