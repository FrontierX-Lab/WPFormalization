import Papers.WP.Proof.Critical.TrueCutExpectation.Weights
import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget

/-! The old finite orbit TYPE is used only as a complete numerical catalogue
of cut isomorphism classes. No old orbitMem is inferred for an actual tuple. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.TrueCutExpectation
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open TrueCutRecording
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {g n r : ℕ} (X : G.Moduli g n (fun _=>0))
local notation "B" => A.model g n X
local notation "l" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B)
local instance : DiscreteTopology (l).group := CoherentLift.source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := CoherentLift.source_lift_free (B).surface l
variable {W : ℝ}

/-- Completeness and uniqueness here concern numerical cut isomorphism
classes ONLY, not the geometric membership predicate of old T. -/
theorem exists_unique_catalogue
    (β : Fin n≃ParabolicCuspClass (l).group) (σ : Window B r W) :
    ∃!o : T.Orbit g n r,Nonempty ((descriptor B (hcA g n X) l β σ).Isomorphism (T.cut o)) := by
  have he:=OriginalMarkedCut.cut_euler B (hcA g n X) l (nativeTuple B (hcA g n X) l σ)
    (nativeTuple_injective B (hcA g n X) l σ) (nativeTuple_simple B (hcA g n X) l σ)
    (nativeTuple_disjoint B (hcA g n X) l σ) β (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at he
  obtain ⟨o,ho⟩:=T.cut_realizes (descriptor B (hcA g n X) l β σ)
    (OriginalMarkedCut.cut_stable B (hcA g n X) l (nativeTuple B (hcA g n X) l σ)
      (nativeTuple_injective B (hcA g n X) l σ) (nativeTuple_simple B (hcA g n X) l σ)
      (nativeTuple_disjoint B (hcA g n X) l σ) β)
    (descriptor_connected B (hcA g n X) l β σ) he
  refine ⟨o,ho,?_⟩
  intro p hp
  exact T.cut_classifies p o ⟨hp.some.symm.trans ho.some⟩

theorem weighted_catalogue_partition
    (β : Fin n≃ParabolicCuspClass (l).group) (σ : Window B r W) (C : ℝ) :
    (∑o : T.Orbit g n r,if Nonempty ((descriptor B (hcA g n X) l β σ).Isomorphism (T.cut o))
      then (rootWeight (T.cut o) C:ℝ≥0∞) else 0)=
      (rootWeight (descriptor B (hcA g n X) l β σ) C:ℝ≥0∞) := by
  obtain ⟨o,ho,huniq⟩:=exists_unique_catalogue A T hcA X β σ
  rw [Finset.sum_eq_single o]
  · rw [ite_eq_left ho,rootWeight_iso ho.some C]
  · intro p _hp hpo
    exact ite_eq_right (fun hp=>hpo (huniq p hp))
  · intro ho
    exact (ho (Finset.mem_univ o)).elim

end WP.V5.Stage1.TrueCutExpectation
