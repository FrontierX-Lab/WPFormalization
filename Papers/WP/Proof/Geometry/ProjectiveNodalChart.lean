import Papers.WP.Proof.Geometry.ProjectiveNodalGluing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology
open scoped ContDiff

/-- Actual finite-coordinate chart into the total space; the parameter is x*y. -/
def affineTotal (z : ℂ × ℂ) : Total :=
  ⟨(z.1 * z.2, ((z.1 : PLine), (z.2 : PLine))), rfl⟩

theorem continuous_affineTotal : Continuous affineTotal :=
  ((continuous_fst.mul continuous_snd).prodMk
    ((OnePoint.continuous_coe.comp continuous_fst).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))).subtype_mk _

theorem affineTotal_isEmbedding : IsEmbedding affineTotal := by
  apply IsEmbedding.of_comp continuous_affineTotal
    (continuous_snd.comp continuous_subtype_val)
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding

theorem affineTotal_range : range affineTotal =
    {p : Total | p.val.2.1 ≠ (∞ : PLine) ∧ p.val.2.2 ≠ (∞ : PLine)} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hx
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hy
    refine ⟨(x, y), Subtype.ext ?_⟩
    have he : x * y = p.val.1 := by
      have h := p.property
      rw [← hx, ← hy] at h
      exact h
    exact Prod.ext he (Prod.ext hx hy)

theorem affineTotal_isOpenEmbedding : IsOpenEmbedding affineTotal := by
  refine ⟨affineTotal_isEmbedding, ?_⟩
  rw [affineTotal_range]
  exact (isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).inter
    (isOpen_ne.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

/-- A homeomorphism onto an actual open subset of the original total-space topology. -/
def affineTotalChart : (ℂ × ℂ) ≃ₜ range affineTotal := affineTotal_isEmbedding.toHomeomorph

@[simp] theorem affineTotalChart_apply (z : ℂ × ℂ) :
    (affineTotalChart z).val = affineTotal z := rfl

@[simp] theorem parameter_affineTotal (z : ℂ × ℂ) :
    parameter (affineTotal z) = z.1 * z.2 := rfl

theorem parameter_affineTotal_analytic : ContDiff ℂ ω (parameter ∘ affineTotal) :=
  contDiff_fst.mul contDiff_snd

theorem parameter_affineTotal_fderiv (z v : ℂ × ℂ) :
    fderiv ℂ (parameter ∘ affineTotal) z v = z.1 * v.2 + z.2 * v.1 := by
  have hd : HasFDerivAt (parameter ∘ affineTotal)
      (z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hasFDerivAt_fst.mul hasFDerivAt_snd
  rw [hd.fderiv]
  rfl

/-- The only critical point in this actual chart is the ordinary node. -/
theorem parameter_affineTotal_critical_iff (z : ℂ × ℂ) :
    fderiv ℂ (parameter ∘ affineTotal) z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    have hx := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f (0, 1)) h
    have hy := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f (1, 0)) h
    rw [parameter_affineTotal_fderiv] at hx hy
    apply Prod.ext
    · simpa using hx
    · simpa using hy
  · rintro rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [parameter_affineTotal_fderiv]

theorem parameter_affineTotal_submersion (z : ℂ × ℂ) (hz : z ≠ (0, 0)) :
    Function.Surjective (fderiv ℂ (parameter ∘ affineTotal) z) := by
  intro w
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := by
      intro h
      exact hz (Prod.ext hx h)
    refine ⟨(w / z.2, 0), ?_⟩
    rw [parameter_affineTotal_fderiv]
    simp only [hx, mul_zero, zero_add]
    field_simp
  · refine ⟨(0, w / z.1), ?_⟩
    rw [parameter_affineTotal_fderiv]
    simp only [mul_zero, add_zero]
    field_simp

@[simp] theorem affineTotal_fiber_iff (t : ℂ) (z : ℂ × ℂ) :
    parameter (affineTotal z) = t ↔ z.1 * z.2 = t := Iff.rfl

def totalNode : Total := ⟨(0, node.val), node.property⟩

@[simp] theorem affineTotal_origin : affineTotal (0, 0) = totalNode := by
  apply Subtype.ext
  simp [affineTotal, totalNode, node, leftComponent]

theorem totalNode_mem_affineChart : totalNode ∈ range affineTotal := ⟨(0, 0), affineTotal_origin⟩

/-- The actual finite fiber equation, with its usual complex-plane subspace topology. -/
abbrev AffineFiber (t : ℂ) := {z : ℂ × ℂ // z.1 * z.2 = t}

def affineFiberMap (t : ℂ) (z : AffineFiber t) : Fiber t :=
  ⟨((z.val.1 : PLine), (z.val.2 : PLine)), z.property⟩

theorem continuous_affineFiberMap (t : ℂ) : Continuous (affineFiberMap t) :=
  (((OnePoint.continuous_coe.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _

theorem affineFiberMap_isEmbedding (t : ℂ) : IsEmbedding (affineFiberMap t) := by
  apply IsEmbedding.of_comp (continuous_affineFiberMap t) continuous_subtype_val
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.prodMap
    OnePoint.isOpenEmbedding_coe.isEmbedding).comp IsEmbedding.subtypeVal

theorem affineFiberMap_range (t : ℂ) : range (affineFiberMap t) =
    {p : Fiber t | p.val.1 ≠ (∞ : PLine) ∧ p.val.2 ≠ (∞ : PLine)} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hx
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hy
    have he : x * y = t := by
      have h := p.property
      rw [← hx, ← hy] at h
      exact h
    exact ⟨⟨(x, y), he⟩, Subtype.ext (Prod.ext hx hy)⟩

theorem affineFiberMap_isOpenEmbedding (t : ℂ) : IsOpenEmbedding (affineFiberMap t) := by
  refine ⟨affineFiberMap_isEmbedding t, ?_⟩
  rw [affineFiberMap_range]
  exact (isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val))

/-- The open neighborhood of the actual node is precisely the ordinary xy=0 node. -/
def affineFiberChart (t : ℂ) : AffineFiber t ≃ₜ range (affineFiberMap t) :=
  (affineFiberMap_isEmbedding t).toHomeomorph

@[simp] theorem affineFiberChart_apply (t : ℂ) (z : AffineFiber t) :
    (affineFiberChart t z).val = affineFiberMap t z := rfl

theorem node_mem_affineFiberChart : node ∈ range (affineFiberMap 0) :=
  ⟨⟨(0, 0), by simp⟩, rfl⟩

end WP.Geometry.ProjectiveNodal
