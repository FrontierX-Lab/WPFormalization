import Papers.WP.Proof.Geometry.KernelCoordinates
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.Structures

noncomputable section
namespace WP.Geometry.KernelBundleProbe
open WP.Geometry.KernelCoordinateProbe Bundle Set Topology

def kernelEquivRight (a b : ℂ) (hb : b ≠ 0) : (functional a b).ker ≃ₗ[ℂ] ℂ where
  toFun v := v.val.1
  invFun z := ⟨(z,-(a/b)*z), by change a*z+b*(-(a/b)*z)=0; field_simp; ring⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hv : a*v.val.1+b*v.val.2=0 := v.property
      field_simp
      linear_combination -hv
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {B : Type*} [TopologicalSpace B] (a b : B → ℂ)

abbrev Fiber (x : B) : Type := (functional (a x) (b x)).ker
abbrev Total := Bundle.TotalSpace ℂ (Fiber a b)

def intoAmbient (p : Total a b) : B × (ℂ × ℂ) := (p.proj,p.snd.val)

instance totalTopology : TopologicalSpace (Total a b) :=
  TopologicalSpace.induced (intoAmbient a b) inferInstance

theorem intoAmbient_isInducing : IsInducing (intoAmbient a b) := ⟨rfl⟩

theorem intoAmbient_isEmbedding : IsEmbedding (intoAmbient a b) := by
  refine ⟨intoAmbient_isInducing a b, ?_⟩
  rintro ⟨x,v⟩ ⟨y,w⟩ h
  obtain rfl : x = y := congrArg Prod.fst h
  have hv : v = w := Subtype.ext (congrArg Prod.snd h)
  subst w
  rfl

theorem continuous_intoAmbient : Continuous (intoAmbient a b) := (intoAmbient_isInducing a b).continuous

theorem totalMk_isInducing (x : B) : IsInducing (Bundle.TotalSpace.mk (F := ℂ) x : Fiber a b x → Total a b) := by
  apply (intoAmbient_isInducing a b).of_comp_iff.mp
  exact isInducing_const_prod.mpr IsInducing.subtypeVal

def coefficient (i : Bool) : B → ℂ := if i then b else a
def coordinate (i : Bool) (x : B) (v : Fiber a b x) : ℂ := if i then v.val.1 else v.val.2

def fiberEquiv (i : Bool) (x : B) (hx : coefficient a b i x ≠ 0) : Fiber a b x ≃L[ℂ] ℂ := by
  cases i
  · exact kernelContinuousEquivLeft (a x) (b x) hx
  · exact (kernelEquivRight (a x) (b x) hx).toContinuousLinearEquiv

omit [TopologicalSpace B] in
theorem fiberEquiv_apply (i : Bool) (x : B) (hx : coefficient a b i x ≠ 0) (v : Fiber a b x) :
    fiberEquiv a b i x hx v = coordinate a b i x v := by cases i <;> rfl

def frame (i : Bool) (x : B) (z : ℂ) : ℂ × ℂ :=
  if i then (z,-(a x/b x)*z) else (-(b x/a x)*z,z)

omit [TopologicalSpace B] in
theorem fiberEquiv_symm_apply (i : Bool) (x : B) (hx : coefficient a b i x ≠ 0) (z : ℂ) :
    ((fiberEquiv a b i x hx).symm z).val = frame a b i x z := by cases i <;> rfl

def chartForward (i : Bool) (p : Total a b) : B × ℂ := (p.proj,coordinate a b i p.proj p.snd)

def chartInverse (i : Bool) (q : B × ℂ) : Total a b :=
  ⟨q.1, if h : coefficient a b i q.1 ≠ 0 then (fiberEquiv a b i q.1 h).symm q.2 else 0⟩

omit [TopologicalSpace B] in
theorem chartInverse_forward (i : Bool) (p : Total a b) (hp : coefficient a b i p.proj ≠ 0) :
    chartInverse a b i (chartForward a b i p) = p := by
  rcases p with ⟨x,v⟩
  change (⟨x, if h : coefficient a b i x ≠ 0 then
    (fiberEquiv a b i x h).symm (coordinate a b i x v) else 0⟩ : Total a b) = ⟨x,v⟩
  rw [dite_eq_left hp, ← fiberEquiv_apply a b i x hp, (fiberEquiv a b i x hp).symm_apply_apply]

omit [TopologicalSpace B] in
theorem chartForward_inverse (i : Bool) (q : B × ℂ) (hq : coefficient a b i q.1 ≠ 0) :
    chartForward a b i (chartInverse a b i q) = q := by
  apply Prod.ext
  · rfl
  change coordinate a b i q.1 (if h : coefficient a b i q.1 ≠ 0 then
    (fiberEquiv a b i q.1 h).symm q.2 else 0) = q.2
  rw [dite_eq_left hq, ← fiberEquiv_apply a b i q.1 hq, (fiberEquiv a b i q.1 hq).apply_symm_apply]

omit [TopologicalSpace B] in
theorem intoAmbient_chartInverse (i : Bool) (q : B × ℂ) (hq : coefficient a b i q.1 ≠ 0) :
    intoAmbient a b (chartInverse a b i q) = (q.1,frame a b i q.1 q.2) := by
  change (q.1,(if h : coefficient a b i q.1 ≠ 0 then
    (fiberEquiv a b i q.1 h).symm q.2 else 0).val) = _
  rw [dite_eq_left hq, fiberEquiv_symm_apply]

theorem coefficient_continuous (ha : Continuous a) (hb : Continuous b) (i : Bool) :
    Continuous (coefficient a b i) := by cases i <;> assumption

theorem chartForward_continuous (i : Bool) : Continuous (chartForward a b i) := by
  cases i
  · exact (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp (continuous_intoAmbient a b)
  · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp (continuous_intoAmbient a b)

theorem frame_continuousOn (ha : Continuous a) (hb : Continuous b) (i : Bool) :
    ContinuousOn (fun q : B × ℂ => frame a b i q.1 q.2)
      ({x | coefficient a b i x ≠ 0} ×ˢ univ) := by
  cases i
  · exact ((((hb.comp continuous_fst).continuousOn.div (ha.comp continuous_fst).continuousOn
      (fun q h => h.1)).neg).mul continuousOn_snd).prodMk continuousOn_snd
  · exact continuousOn_snd.prodMk
      ((((ha.comp continuous_fst).continuousOn.div (hb.comp continuous_fst).continuousOn
        (fun q h => h.1)).neg).mul continuousOn_snd)

def kernelTrivialization (ha : Continuous a) (hb : Continuous b) (i : Bool) :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : Total a b → B) where
  toFun := chartForward a b i
  invFun := chartInverse a b i
  source := {p | coefficient a b i p.proj ≠ 0}
  target := {x | coefficient a b i x ≠ 0} ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' := chartInverse_forward a b i
  right_inv' q hq := chartForward_inverse a b i q hq.1
  open_source := isOpen_ne.preimage ((coefficient_continuous a b ha hb i).comp
    (continuous_fst.comp (continuous_intoAmbient a b)))
  open_target := (isOpen_ne.preimage (coefficient_continuous a b ha hb i)).prod isOpen_univ
  continuousOn_toFun := (chartForward_continuous a b i).continuousOn
  continuousOn_invFun := (intoAmbient_isInducing a b).continuousOn_iff.mpr
    ((continuousOn_fst.prodMk (frame_continuousOn a b ha hb i)).congr
      (fun q hq => intoAmbient_chartInverse a b i q hq.1))
  baseSet := {x | coefficient a b i x ≠ 0}
  open_baseSet := isOpen_ne.preimage (coefficient_continuous a b ha hb i)
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance kernelTrivialization_linear (ha : Continuous a) (hb : Continuous b) (i : Bool) :
    (kernelTrivialization a b ha hb i).IsLinear ℂ where
  linear x hx := by
    change IsLinearMap ℂ (coordinate a b i x)
    rw [show coordinate a b i x = (fiberEquiv a b i x hx) from
      funext (fun v => (fiberEquiv_apply a b i x hx v).symm)]
    exact (fiberEquiv a b i x hx).toLinearEquiv.toLinearMap.isLinear

def scalarTransition (i j : Bool) (x : B) : ℂ :=
  if i = j then 1 else if i then -(a x/b x) else -(b x/a x)

theorem kernelTrivialization_coordChange (ha : Continuous a) (hb : Continuous b)
    (i j : Bool) (x : B)
    (hx : x ∈ (kernelTrivialization a b ha hb i).baseSet ∩
      (kernelTrivialization a b ha hb j).baseSet) (z : ℂ) :
    (kernelTrivialization a b ha hb i).coordChangeL ℂ
      (kernelTrivialization a b ha hb j) x z = scalarTransition a b i j x * z := by
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hx]
  change coordinate a b j x (if h : coefficient a b i x ≠ 0 then
    (fiberEquiv a b i x h).symm z else 0) = _
  have hxi : coefficient a b i x ≠ 0 := hx.1
  rw [dite_eq_left hxi]
  cases i <;> cases j <;>
    simp [scalarTransition, coordinate, fiberEquiv, kernelContinuousEquivLeft,
      kernelEquivLeft, kernelEquivRight]

theorem scalarTransition_continuous (ha : Continuous a) (hb : Continuous b) (i j : Bool) :
    ContinuousOn (scalarTransition a b i j)
      ((kernelTrivialization a b ha hb i).baseSet ∩ (kernelTrivialization a b ha hb j).baseSet) := by
  cases i <;> cases j
  · exact continuousOn_const
  · exact (hb.continuousOn.div ha.continuousOn (fun _ h => h.1)).neg
  · exact (ha.continuousOn.div hb.continuousOn (fun _ h => h.1)).neg
  · exact continuousOn_const

def chartIndex (x : B) : Bool := if a x ≠ 0 then false else true

omit [TopologicalSpace B] in
theorem coefficient_chartIndex (hnz : ∀ x, a x ≠ 0 ∨ b x ≠ 0) (x : B) :
    coefficient a b (chartIndex a x) x ≠ 0 := by
  by_cases ha : a x ≠ 0
  · rw [chartIndex, ite_eq_left ha]
    exact ha
  · rw [chartIndex, ite_eq_right ha]
    exact (hnz x).resolve_left ha

/-- A genuine rank-one bundle of the actual kernels, with the ambient-induced topology. -/
@[instance_reducible] def kernelFiberBundle (ha : Continuous a) (hb : Continuous b) (hnz : ∀ x, a x ≠ 0 ∨ b x ≠ 0) :
    FiberBundle ℂ (Fiber a b) where
  totalSpaceMk_isInducing' := totalMk_isInducing a b
  trivializationAtlas' := range (kernelTrivialization a b ha hb)
  trivializationAt' x := kernelTrivialization a b ha hb (chartIndex a x)
  mem_baseSet_trivializationAt' := coefficient_chartIndex a b hnz
  trivialization_mem_atlas' _ := ⟨_,rfl⟩

theorem kernelVectorBundle (ha : Continuous a) (hb : Continuous b) (hnz : ∀ x, a x ≠ 0 ∨ b x ≠ 0) :
    letI := kernelFiberBundle a b ha hb hnz
    VectorBundle ℂ ℂ (Fiber a b) := by
  let _ := kernelFiberBundle a b ha hb hnz
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · intro e he
    have hem : e ∈ range (kernelTrivialization a b ha hb) := he.out
    obtain ⟨i,rfl⟩ := hem
    exact kernelTrivialization_linear a b ha hb i
  · intro e e' he he'
    have hem : e ∈ range (kernelTrivialization a b ha hb) := he.out
    have he'm : e' ∈ range (kernelTrivialization a b ha hb) := he'.out
    obtain ⟨i,rfl⟩ := hem
    obtain ⟨j,rfl⟩ := he'm
    apply ((scalarTransition_continuous a b ha hb i j).smul
      (continuousOn_const : ContinuousOn (fun _ : B => ContinuousLinearMap.id ℂ ℂ) _)).congr
    intro x hx
    apply ContinuousLinearMap.ext
    intro z
    exact kernelTrivialization_coordChange a b ha hb i j x hx z

/-- The bundle total space is homeomorphic to the literal ambient varying-kernel locus. -/
def naturalKernelHomeomorph : Total a b ≃ₜ KernelTotal a b where
  toFun p := ⟨intoAmbient a b p,p.snd.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_intoAmbient a b).subtype_mk _
  continuous_invFun := (intoAmbient_isInducing a b).continuous_iff.mpr continuous_subtype_val

theorem naturalKernelHomeomorph_actual (p : Total a b) :
    (naturalKernelHomeomorph a b p).val = (p.proj,p.snd.val) := rfl

section Analytic
variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℂ EB HB) [ChartedSpace HB B]
open scoped Manifold ContDiff

theorem scalarTransition_analytic (ha : ContMDiff IB 𝓘(ℂ) ω a) (hb : ContMDiff IB 𝓘(ℂ) ω b)
    (i j : Bool) :
    ContMDiffOn IB 𝓘(ℂ) ω (scalarTransition a b i j)
      ((kernelTrivialization a b ha.continuous hb.continuous i).baseSet ∩
        (kernelTrivialization a b ha.continuous hb.continuous j).baseSet) := by
  cases i <;> cases j
  · exact contMDiffOn_const
  · exact (hb.contMDiffOn.div₀ ha.contMDiffOn (fun _ h => h.1)).neg
  · exact (ha.contMDiffOn.div₀ hb.contMDiffOn (fun _ h => h.1)).neg
  · exact contMDiffOn_const

theorem kernelAnalyticBundle (ha : ContMDiff IB 𝓘(ℂ) ω a) (hb : ContMDiff IB 𝓘(ℂ) ω b)
    (hnz : ∀ x, a x ≠ 0 ∨ b x ≠ 0) :
    letI := kernelFiberBundle a b ha.continuous hb.continuous hnz
    letI := kernelVectorBundle a b ha.continuous hb.continuous hnz
    ContMDiffVectorBundle ω ℂ (Fiber a b) IB := by
  let _ := kernelFiberBundle a b ha.continuous hb.continuous hnz
  let _ := kernelVectorBundle a b ha.continuous hb.continuous hnz
  constructor
  intro e e' he he'
  have hem : e ∈ range (kernelTrivialization a b ha.continuous hb.continuous) := he.out
  have he'm : e' ∈ range (kernelTrivialization a b ha.continuous hb.continuous) := he'.out
  obtain ⟨i,rfl⟩ := hem
  obtain ⟨j,rfl⟩ := he'm
  apply ((scalarTransition_analytic a b IB ha hb i j).smul
    (contMDiffOn_const : ContMDiffOn IB 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun _ : B => ContinuousLinearMap.id ℂ ℂ) _)).congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro z
  exact kernelTrivialization_coordChange a b ha.continuous hb.continuous i j x hx z

end Analytic

end WP.Geometry.KernelBundleProbe
