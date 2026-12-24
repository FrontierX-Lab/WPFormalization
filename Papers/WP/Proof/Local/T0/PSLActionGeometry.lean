import Papers.WP.Proof.Local.T0.RootedHolonomyWindows
import Mathlib

/-!
Topological and measure geometry of the actual PSL₂(ℝ) action already
constructed in `RootedHolonomyWindows`. The action descends through the
center. In particular we do not treat the SL inverse image, which contains
−I, as a free deck action.
-/

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open MeasureTheory Topology

namespace WP.V5.RootedHolonomy

instance : T1Space G := by
  apply QuotientGroup.t1Space_iff.mpr
  have he : (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) =
      ⋂ b : SL(2, ℝ), {a : SL(2, ℝ) | b * a = a * b} := by
    ext a
    simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter (fun b => isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

instance : SecondCountableTopology G := by
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : SecondCountableTopology SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.secondCountableTopology
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

instance : MulAction.IsPretransitive G ℍ where
  exists_smul_eq x y := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) x y
    exact ⟨(a : G), ha⟩

/-- Joint continuity descends through the actual open quotient SL→PSL. -/
instance : ContinuousSMul G ℍ where
  continuous_smul := by
    let q : SL(2, ℝ) → G := QuotientGroup.mk
    have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
    apply (hq.prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp
    change Continuous (fun p : SL(2, ℝ) × ℍ => (q p.1) • p.2)
    simpa only [q, psl_mk_smul] using
      (continuous_smul : Continuous (fun p : SL(2, ℝ) × ℍ => p.1 • p.2))

/-- The PSL orbit map is proper because its pullback along the surjective
SL quotient is the existing proper SL orbit map. -/
theorem isProperMap_psl_smul_I : IsProperMap (fun g : G => g • UpperHalfPlane.I) := by
  let q : SL(2, ℝ) → G := QuotientGroup.mk
  apply isProperMap_of_comp_of_surj
    (f := q) (g := fun g : G => g • UpperHalfPlane.I)
    QuotientGroup.continuous_mk (by fun_prop)
  · exact UpperHalfPlane.isProperMap_smul_I
  · exact Quotient.mk_surjective

instance : ProperSMul G ℍ :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_psl_smul_I

/-- Actual PSL maps preserve dx dy/y², with no scaling constant inserted. -/
theorem measurePreserving_psl (g : G) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume := by
  refine Quotient.inductionOn g ?_
  intro a
  exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a) volume

instance : SMulInvariantMeasure G ℍ volume where
  measure_preimage_smul g _s hs :=
    (measurePreserving_psl g).measure_preimage hs.nullMeasurableSet

/-- The usual discrete PSL subgroup action is genuinely properly discontinuous. -/
instance (Γ : Subgroup G) [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ ℍ := by
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  rw [properlyDiscontinuousSMul_iff_properSMul]
  infer_instance

end WP.V5.RootedHolonomy
