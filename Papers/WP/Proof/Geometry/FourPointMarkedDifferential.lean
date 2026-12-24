import Papers.WP.Proof.Geometry.FourPointMarkedCharts
import Papers.WP.Proof.Geometry.KernelBundle

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open OnePoint Set Topology IsManifold Filter
open WP.Geometry.KernelCoordinateProbe WP.Geometry.KernelBundleProbe
open scoped Manifold ContDiff Topology

def chartParameter (k : Fin 3) : (ℂ × ℂ) → ℂ := parameter ∘ parametrization k

theorem fixedGlobalChart_parameter (i k : Fin 3) (p : FourPointTotal)
    (hp : p ∈ (fixedGlobalChart i k).source) :
    chartParameter k (fixedGlobalChart i k p) = baseScalarChart i (fourPointParameter p) := by
  have hs : p ∈ range (includePatch i) := by simpa [includePatchPartial] using hp.1
  obtain ⟨q,rfl⟩ := hs
  have hm : (includePatchPartial i).symm (includePatch i q) ∈ (fixedStableChart k).source := hp.2
  rw [show (includePatchPartial i).symm (includePatch i q) = q from
    (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (includePatch i)] at hm
  rw [fixedStableChart, OpenPartialHomeomorph.subtypeRestr_source] at hm
  rw [fixedGlobalChart_include]
  change chartParameter k (totalChart k q.val) = baseScalarChart i
    (basePatch i ⟨parameter q.val,q.property⟩)
  rw [baseScalarChart_basePatch]
  exact congrArg parameter ((totalChart k).left_inv hm)

theorem fixedGlobalChart_parameter_source (i k : Fin 3) (p : FourPointTotal)
    (hp : p ∈ (fixedGlobalChart i k).source) :
    fourPointParameter p ∈ (baseScalarChart i).source := by
  rw [baseScalarChart_source]
  have hs : p ∈ range (includePatch i) := by simpa [includePatchPartial] using hp.1
  rwa [includePatch_range] at hs

/-- The actual derivative square; both chart differentials are invertible. -/
theorem fixedGlobalChart_differential_square (i k : Fin 3) (p : FourPointTotal)
    (hp : p ∈ (fixedGlobalChart i k).source) :
    (fderiv ℂ (chartParameter k) (fixedGlobalChart i k p)).comp
      (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (fixedGlobalChart i k) p) =
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) (baseScalarChart i) (fourPointParameter p)).comp
      (fourPointParameterDifferential p) := by
  have hpc := fixedGlobalChart_parameter_source i k p hp
  have hchart := (fixedGlobalChart_mdiff i k).mdifferentiableAt hp
  have hbase := (baseScalarChart_mdiff i).mdifferentiableAt hpc
  have hn : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (chartParameter k) (fixedGlobalChart i k p) :=
    (parameter_in_all_coordinates k).contMDiff.mdifferentiableAt (by simp)
  erw [← mfderiv_eq_fderiv, ← mfderiv_comp p hn hchart]
  change _ = (mfderiv 𝓘(ℂ) 𝓘(ℂ) (baseScalarChart i) (fourPointParameter p)).comp
    (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) fourPointParameter p)
  erw [← mfderiv_comp p hbase (fourPointParameter_analytic.mdifferentiableAt (by simp))]
  apply Filter.EventuallyEq.mfderiv_eq
  filter_upwards [(fixedGlobalChart i k).open_source.mem_nhds hp] with q hq
  exact fixedGlobalChart_parameter i k q hq

def markingKernelCoefficients : Fin 4 → ℂ → (ℂ × ℂ) :=
  ![fun _ => (1,0),fun _ => (1,0),fun u => (u,1),fun u => (1,u)]

theorem chartParameter_deriv_at_mark (a : Fin 4) (u : ℂ) :
    fderiv ℂ (chartParameter (markChartIndex a)) (markChartCoordinates a u) =
      functional (markingKernelCoefficients a u).1 (markingKernelCoefficients a u).2 := by
  apply ContinuousLinearMap.ext
  intro v
  fin_cases a
  · change fderiv ℂ (fun z : ℂ × ℂ => z.1) (u,0) v = functional 1 0 v
    rw [fderiv_fst, functional_apply]
    simp
  · change fderiv ℂ (fun z : ℂ × ℂ => z.1) (u,0) v = functional 1 0 v
    rw [fderiv_fst, functional_apply]
    simp
  · change fderiv ℂ (parameter ∘ affineTotal) (1,u) v = functional u 1 v
    rw [parameter_affineTotal_fderiv, functional_apply]
    ring
  · change fderiv ℂ (parameter ∘ affineTotal) (u,1) v = functional 1 u v
    rw [parameter_affineTotal_fderiv, functional_apply]
    ring

def markingModelKernelEquiv (a : Fin 4) (u : ℂ) :
    (functional (markingKernelCoefficients a u).1 (markingKernelCoefficients a u).2).ker ≃L[ℂ] ℂ :=
  match a with
  | ⟨0, _⟩ => kernelContinuousEquivLeft 1 0 one_ne_zero
  | ⟨1, _⟩ => kernelContinuousEquivLeft 1 0 one_ne_zero
  | ⟨2, _⟩ => (kernelEquivRight u 1 one_ne_zero).toContinuousLinearEquiv
  | ⟨3, _⟩ => kernelContinuousEquivLeft 1 u one_ne_zero
  | ⟨n + 4, h⟩ => False.elim (by omega)

def kernelEquivOfSquare (A D : (ℂ × ℂ) →L[ℂ] ℂ) (S : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (T : ℂ ≃L[ℂ] ℂ) (h : T.toContinuousLinearMap.comp A = D.comp S.toContinuousLinearMap) :
    A.ker ≃L[ℂ] D.ker where
  toFun v := ⟨S v.val, by
    have he := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f v.val) h
    change D (S v.val) = 0
    have hv : A v.val = 0 := v.property
    change T (A v.val) = D (S v.val) at he
    rw [← he,hv,map_zero]⟩
  invFun w := ⟨S.symm w.val, by
    apply T.injective
    have he := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f (S.symm w.val)) h
    change T (A (S.symm w.val)) = T 0
    change T (A (S.symm w.val)) = D (S (S.symm w.val)) at he
    rw [he,S.apply_symm_apply,map_zero]
    exact w.property⟩
  left_inv v := Subtype.ext (S.symm_apply_apply v.val)
  right_inv w := Subtype.ext (S.apply_symm_apply w.val)
  map_add' v w := Subtype.ext (S.map_add v.val w.val)
  map_smul' c v := Subtype.ext (S.map_smul c v.val)
  continuous_toFun := (S.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (S.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- A coordinate on the actual vertical tangent kernel along each of the three marked patches. -/
def markedVerticalCoordinate (a : Fin 4) (i : Fin 3) (u : StableBase) :
    fourPointVerticalTangent (fourPointSection a (basePatch i u)) ≃L[ℂ] ℂ := by
  let k := markChartIndex (boundaryRelabel i a)
  let p := fourPointSection a (basePatch i u)
  have hp : p ∈ (fixedGlobalChart i k).source := marked_global_chart_source a i u
  have hb : fourPointParameter p ∈ (baseScalarChart i).source := fixedGlobalChart_parameter_source i k p hp
  let S := (fixedGlobalChart_mdiff i k).mfderiv hp
  let T := (baseScalarChart_mdiff i).mfderiv hb
  refine (kernelEquivOfSquare (fourPointParameterDifferential p)
    (functional (markingKernelCoefficients (boundaryRelabel i a) u.val).1
      (markingKernelCoefficients (boundaryRelabel i a) u.val).2) S T ?_).trans
        (markingModelKernelEquiv (boundaryRelabel i a) u.val)
  have h := (fixedGlobalChart_differential_square i k p hp).symm
  change T.toContinuousLinearMap.comp (fourPointParameterDifferential p) =
    (fderiv ℂ (chartParameter k) (fixedGlobalChart i k p)).comp S.toContinuousLinearMap at h
  rw [show fixedGlobalChart i k p = markChartCoordinates (boundaryRelabel i a) u.val from
    marked_global_chart_coordinates a i u, chartParameter_deriv_at_mark] at h
  exact h


def markedModelCoordinate (a : Fin 4) : (ℂ × ℂ) →L[ℂ] ℂ :=
  if a = 2 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

def markedModelFrame (a : Fin 4) (u z : ℂ) : ℂ × ℂ :=
  if a = 2 then (z,-u*z) else if a = 3 then (-u*z,z) else (0,z)

theorem markingModelKernelEquiv_apply (a : Fin 4) (u : ℂ)
    (v : (functional (markingKernelCoefficients a u).1 (markingKernelCoefficients a u).2).ker) :
    markingModelKernelEquiv a u v = markedModelCoordinate a v.val := by
  fin_cases a <;> rfl

theorem markingModelKernelEquiv_symm_val (a : Fin 4) (u z : ℂ) :
    ((markingModelKernelEquiv a u).symm z).val = markedModelFrame a u z := by
  fin_cases a
  · change (-(0/1)*z,z) = _
    simp [markedModelFrame]
  · change (-(0/1)*z,z) = _
    simp [markedModelFrame]
  · change (z,-(u/1)*z) = _
    simp [markedModelFrame]
  · change (-(u/1)*z,z) = _
    simp [markedModelFrame]

theorem marked_global_chart_source_of_base (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) :
    fourPointSection a b ∈ (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).source := by
  obtain ⟨u,rfl⟩ := hb
  exact marked_global_chart_source a i u

theorem marked_global_chart_coordinates_of_base (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) :
    fixedGlobalChart i (markChartIndex (boundaryRelabel i a)) (fourPointSection a b) =
      markChartCoordinates (boundaryRelabel i a) (baseScalarChart i b) := by
  obtain ⟨u,rfl⟩ := hb
  rw [baseScalarChart_basePatch]
  exact marked_global_chart_coordinates a i u

def markedVerticalToModel (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) :
    fourPointVerticalTangent (fourPointSection a b) ≃L[ℂ]
      (functional (markingKernelCoefficients (boundaryRelabel i a) (baseScalarChart i b)).1
        (markingKernelCoefficients (boundaryRelabel i a) (baseScalarChart i b)).2).ker := by
  let k := markChartIndex (boundaryRelabel i a)
  let p := fourPointSection a b
  have hp : p ∈ (fixedGlobalChart i k).source := marked_global_chart_source_of_base a i b hb
  have hpb := fixedGlobalChart_parameter_source i k p hp
  let S := (fixedGlobalChart_mdiff i k).mfderiv hp
  let T := (baseScalarChart_mdiff i).mfderiv hpb
  refine (kernelEquivOfSquare (fourPointParameterDifferential p)
    (functional (markingKernelCoefficients (boundaryRelabel i a) (baseScalarChart i b)).1
      (markingKernelCoefficients (boundaryRelabel i a) (baseScalarChart i b)).2) S T ?_)
  have h := (fixedGlobalChart_differential_square i k p hp).symm
  change T.toContinuousLinearMap.comp (fourPointParameterDifferential p) =
    (fderiv ℂ (chartParameter k) (fixedGlobalChart i k p)).comp S.toContinuousLinearMap at h
  rw [marked_global_chart_coordinates_of_base a i b hb, chartParameter_deriv_at_mark] at h
  exact h

theorem markedVerticalToModel_val (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (v : fourPointVerticalTangent (fourPointSection a b)) :
    (markedVerticalToModel a i b hb v).val =
      mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
        (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))) (fourPointSection a b) v.val := rfl

def markedVerticalCoordinateAt (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) :
    fourPointVerticalTangent (fourPointSection a b) ≃L[ℂ] ℂ :=
  (markedVerticalToModel a i b hb).trans
    (markingModelKernelEquiv (boundaryRelabel i a) (baseScalarChart i b))

theorem markedVerticalCoordinateAt_apply (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (v : fourPointVerticalTangent (fourPointSection a b)) :
    markedVerticalCoordinateAt a i b hb v = markedModelCoordinate (boundaryRelabel i a)
      (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
        (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))) (fourPointSection a b) v.val) := by
  rw [markedVerticalCoordinateAt, ContinuousLinearEquiv.trans_apply,
    markingModelKernelEquiv_apply, markedVerticalToModel_val]

theorem markedVerticalCoordinateAt_symm_val (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (z : ℂ) :
    ((markedVerticalCoordinateAt a i b hb).symm z).val =
      mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
        (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).symm
        (fixedGlobalChart i (markChartIndex (boundaryRelabel i a)) (fourPointSection a b))
        (markedModelFrame (boundaryRelabel i a) (baseScalarChart i b) z) := by
  change (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
    (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).symm
    (fixedGlobalChart i (markChartIndex (boundaryRelabel i a)) (fourPointSection a b)))
    ((markingModelKernelEquiv (boundaryRelabel i a) (baseScalarChart i b)).symm z).val = _
  rw [markingModelKernelEquiv_symm_val]

end WP.Geometry.ProjectiveNodal
