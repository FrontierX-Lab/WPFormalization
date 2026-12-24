import Papers.WP.Proof.Geometry.TautologicalFiber
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal Bundle Set Topology
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable

abbrev TautologicalTotal := TotalSpace ℂ TautologicalFiber

def intoAmbient (p : TautologicalTotal) : PLine × (ℂ × ℂ) := (p.proj,p.snd.val)

/-- The natural subspace topology of the actual tautological incidence locus. -/
instance tautologicalTotalTopology : TopologicalSpace TautologicalTotal :=
  TopologicalSpace.induced intoAmbient inferInstance

theorem intoAmbient_isInducing : IsInducing intoAmbient := ⟨rfl⟩

theorem intoAmbient_isEmbedding : IsEmbedding intoAmbient := by
  refine ⟨intoAmbient_isInducing,?_⟩
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  obtain rfl : p=q := congrArg Prod.fst h
  have hv : v=w := Subtype.ext (congrArg Prod.snd h)
  subst w
  rfl

theorem intoAmbient_continuous : Continuous intoAmbient := intoAmbient_isInducing.continuous

theorem tautological_totalMk_isInducing (p : PLine) :
    IsInducing (TotalSpace.mk (F:=ℂ) p : TautologicalFiber p → TautologicalTotal) := by
  apply intoAmbient_isInducing.of_comp_iff.mp
  exact isInducing_const_prod.mpr IsInducing.subtypeVal

def bundleForward (i : Bool) (p : TautologicalTotal) : PLine × ℂ :=
  (p.proj,fiberCoordinate i p.proj p.snd)

def bundleInverse (i : Bool) (q : PLine × ℂ) : TautologicalTotal :=
  ⟨q.1,if h : q.1∈(lineChart i).source then (fiberEquiv i q.1 h).symm q.2 else 0⟩

theorem bundleInverse_forward (i : Bool) (p : TautologicalTotal)
    (hp : p.proj∈(lineChart i).source) : bundleInverse i (bundleForward i p)=p := by
  rcases p with ⟨p,v⟩
  change (⟨p,if h : p∈(lineChart i).source then
    (fiberEquiv i p h).symm (fiberCoordinate i p v) else 0⟩ : TautologicalTotal)=⟨p,v⟩
  rw [dite_eq_left hp,←fiberEquiv_apply i p hp,(fiberEquiv i p hp).symm_apply_apply]

theorem bundleForward_inverse (i : Bool) (q : PLine × ℂ)
    (hq : q.1∈(lineChart i).source) : bundleForward i (bundleInverse i q)=q := by
  apply Prod.ext
  · rfl
  change fiberCoordinate i q.1 (if h : q.1∈(lineChart i).source then
    (fiberEquiv i q.1 h).symm q.2 else 0)=q.2
  rw [dite_eq_left hq,←fiberEquiv_apply i q.1 hq,(fiberEquiv i q.1 hq).apply_symm_apply]

theorem intoAmbient_bundleInverse (i : Bool) (q : PLine × ℂ)
    (hq : q.1∈(lineChart i).source) :
    intoAmbient (bundleInverse i q)=(q.1,q.2 • patchVector i (lineChart i q.1)) := by
  change (q.1,(if h : q.1∈(lineChart i).source then
    (fiberEquiv i q.1 h).symm q.2 else 0).val)=_
  rw [dite_eq_left hq,fiberEquiv_symm_apply]

theorem bundleForward_continuous (i : Bool) : Continuous (bundleForward i) := by
  cases i
  · exact (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp intoAmbient_continuous
  · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp intoAmbient_continuous

theorem patchVector_continuous (i : Bool) : Continuous (patchVector i) := by
  cases i
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id

theorem ambientFrame_continuousOn (i : Bool) :
    ContinuousOn (fun q : PLine × ℂ => q.2 • patchVector i (lineChart i q.1))
      ((lineChart i).source ×ˢ univ) := by
  apply continuousOn_snd.smul
  exact (patchVector_continuous i).comp_continuousOn
    ((lineChart i).continuousOn.comp continuousOn_fst (fun _ h => h.1))

def tautologicalTrivialization (i : Bool) :
    Bundle.Trivialization ℂ (TotalSpace.proj : TautologicalTotal → PLine) where
  toFun := bundleForward i
  invFun := bundleInverse i
  source := {p | p.proj∈(lineChart i).source}
  target := (lineChart i).source ×ˢ univ
  map_source' _ hp := ⟨hp,mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' := bundleInverse_forward i
  right_inv' q hq := bundleForward_inverse i q hq.1
  open_source := (lineChart i).open_source.preimage (continuous_fst.comp intoAmbient_continuous)
  open_target := (lineChart i).open_source.prod isOpen_univ
  continuousOn_toFun := (bundleForward_continuous i).continuousOn
  continuousOn_invFun := intoAmbient_isInducing.continuousOn_iff.mpr
    ((continuousOn_fst.prodMk (ambientFrame_continuousOn i)).congr
      (fun q hq => intoAmbient_bundleInverse i q hq.1))
  baseSet := (lineChart i).source
  open_baseSet := (lineChart i).open_source
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance tautologicalTrivialization_linear (i : Bool) :
    (tautologicalTrivialization i).IsLinear ℂ where
  linear p hp := by
    change IsLinearMap ℂ (fiberCoordinate i p)
    rw [show fiberCoordinate i p = fiberEquiv i p hp from rfl]
    exact (fiberEquiv i p hp).toLinearEquiv.toLinearMap.isLinear

def scalarTransition (i j : Bool) (p : PLine) : ℂ :=
  if i=j then 1 else lineChart i p

theorem tautologicalTrivialization_coordChange (i j : Bool) (p : PLine)
    (hp : p∈(tautologicalTrivialization i).baseSet∩(tautologicalTrivialization j).baseSet)
    (c : ℂ) : (tautologicalTrivialization i).coordChangeL ℂ
      (tautologicalTrivialization j) p c=scalarTransition i j p*c := by
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hp]
  change fiberCoordinate j p (if h : p∈(lineChart i).source then
    (fiberEquiv i p h).symm c else 0)=_
  have hpi : p∈(lineChart i).source := hp.1
  rw [dite_eq_left hpi]
  cases i <;> cases j <;>
    simp [scalarTransition,fiberCoordinate,fiberEquiv,fiberLinearEquiv,patchVector,mul_comm]

theorem scalarTransition_continuousOn (i j : Bool) :
    ContinuousOn (scalarTransition i j)
      ((tautologicalTrivialization i).baseSet∩(tautologicalTrivialization j).baseSet) := by
  cases i <;> cases j
  · exact continuousOn_const
  · exact (lineChart false).continuousOn.mono inter_subset_left
  · exact (lineChart true).continuousOn.mono inter_subset_left
  · exact continuousOn_const

instance tautologicalFiberBundle : FiberBundle ℂ TautologicalFiber where
  totalSpaceMk_isInducing' := tautological_totalMk_isInducing
  trivializationAtlas' := range tautologicalTrivialization
  trivializationAt' p := tautologicalTrivialization (Classical.choose (exists_lineChart p))
  mem_baseSet_trivializationAt' p := Classical.choose_spec (exists_lineChart p)
  trivialization_mem_atlas' _ := ⟨_,rfl⟩

instance tautologicalVectorBundle : VectorBundle ℂ ℂ TautologicalFiber where
  trivialization_linear' := by
    intro e he
    have hem : e∈range tautologicalTrivialization := he.out
    obtain ⟨i,rfl⟩ := hem
    exact tautologicalTrivialization_linear i
  continuousOn_coordChange' := by
    intro e e' he he'
    have hem : e∈range tautologicalTrivialization := he.out
    have he'm : e'∈range tautologicalTrivialization := he'.out
    obtain ⟨i,rfl⟩ := hem
    obtain ⟨j,rfl⟩ := he'm
    apply ((scalarTransition_continuousOn i j).smul
      (continuousOn_const : ContinuousOn (fun _ : PLine => ContinuousLinearMap.id ℂ ℂ) _)).congr
    intro p hp
    apply ContinuousLinearMap.ext
    intro c
    exact tautologicalTrivialization_coordChange i j p hp c

end WP.Geometry.ProjectiveLineBundle
