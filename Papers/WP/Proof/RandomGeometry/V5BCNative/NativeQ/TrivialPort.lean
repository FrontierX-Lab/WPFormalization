import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.ChildPositivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.RootShapes
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.Probability

/-! The actual one-red nil root has precisely one actual BLACK port. Splitting
its child array gives a positive size-n forest event for every n>=2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

def trivialRootPatch : PatchShape := ⟨.nil,some (Sum.inl ())⟩

def trivialBlackPort : BlackPort trivialRootPatch := ⟨Sum.inr (),by simp [trivialRootPatch]⟩

instance trivialBlackPort_unique : Unique (BlackPort trivialRootPatch) where
  default := trivialBlackPort
  uniq := by
    rintro ⟨j,hj⟩
    rcases j with u | u
    · cases u
      simp [trivialRootPatch] at hj
    · cases u
      rfl

theorem trivial_children_sum (c : FiniteChildren trivialRootPatch) :
    (∑ j : BlackPort trivialRootPatch, (c j).1.numLeaves) = (c trivialBlackPort).1.numLeaves := by
  exact @Fintype.sum_subsingleton ℕ (BlackPort trivialRootPatch)
    (blackPort_fintype trivialRootPatch) inferInstance inferInstance
    (fun j => (c j).1.numLeaves) trivialBlackPort

theorem trivial_child_eval_measurePreserving :
    MeasurePreserving (fun c : FiniteChildren trivialRootPatch => c trivialBlackPort)
      (Measure.pi (fun _ : BlackPort trivialRootPatch => ordinaryChildLaw)) ordinaryChildLaw := by
  have h := measurePreserving_funUnique ordinaryChildLaw (BlackPort trivialRootPatch)
  convert h using 1 <;> congr!

theorem trivial_forest_size_event (n : ℕ) (hn : 1 ≤ n)
    (root : Coordinates trivialRootPatch.shape × PatchRootMark trivialRootPatch) :
    {c : FiniteChildren trivialRootPatch | forestLeafCount ⟨trivialRootPatch,(root,c)⟩ = n} =
      (fun c : FiniteChildren trivialRootPatch => c trivialBlackPort) ⁻¹'
        {t : FiniteTree | t.1.numLeaves = n-1} := by
  ext c
  simp only [Set.mem_setOf_eq,Set.mem_preimage,forestLeafCount,trivial_children_sum]
  change (1 + (c trivialBlackPort).1.numLeaves = n) ↔ (c trivialBlackPort).1.numLeaves = n-1
  omega

theorem trivial_forest_size_mass (n : ℕ) (hn : 1 ≤ n)
    (root : Coordinates trivialRootPatch.shape × PatchRootMark trivialRootPatch) :
    (Measure.pi (fun _ : BlackPort trivialRootPatch => ordinaryChildLaw))
      {c : FiniteChildren trivialRootPatch | forestLeafCount ⟨trivialRootPatch,(root,c)⟩ = n} =
      ordinaryLeafMass (n-1) := by
  have hm : MeasurableSet {t : FiniteTree | t.1.numLeaves = n-1} :=
    measurable_nonrootLeaves (measurableSet_singleton (n-1))
  rw [trivial_forest_size_event n hn root,
    ← Measure.map_apply trivial_child_eval_measurePreserving.measurable hm,
    trivial_child_eval_measurePreserving.map_eq]
  rfl

theorem trivial_attach_size_mass (n : ℕ) (hn : 1 ≤ n)
    (root : Coordinates trivialRootPatch.shape × PatchRootMark trivialRootPatch) :
    attachOrdinaryChildren ⟨trivialRootPatch,root⟩ {d | forestLeafCount d = n} =
      ordinaryLeafMass (n-1) := by
  have hm : Measurable (fun c : FiniteChildren trivialRootPatch =>
      (⟨trivialRootPatch,(root,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion trivialRootPatch).comp
      (measurable_const.prodMk measurable_id)
  rw [attachOrdinaryChildren,Measure.map_apply hm (measurableSet_forestSize n)]
  exact trivial_forest_size_mass n hn root

end WP.V5.Brownian.BC.NativeQ
