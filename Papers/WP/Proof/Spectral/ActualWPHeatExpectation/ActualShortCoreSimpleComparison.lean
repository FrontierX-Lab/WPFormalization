import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FullHeatInverseCoreEnvelope
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.SimpleInverseExpectation
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple

/-! The very same actual short SL cores pull back through the complete
coherent/source class equivalence to the original SIMPLE primitive catalogue.
Physical length is preserved, and inverse-core sums are bounded by the real
single-curve statistic whose fixed-type MI integral was proved finite. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicThin

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

def ambientPrimitiveClassEquiv : H.Primitive g n X ≃ Classes.Primitive l.group :=
  (A.primitiveEquiv g n X).trans (WP.V5.Stage1.CoherentLift.primitiveEquiv
    (A.model g n X).surface (AC.complete_domain g n X) (A.model g n X).curves l)

theorem ambientPrimitiveClassEquiv_length (gamma : H.Primitive g n X) :
    Classes.length l.group (ambientPrimitiveClassEquiv A T AC X l gamma) = H.length gamma := by
  exact (WP.V5.Stage1.CoherentLift.primitiveEquiv_length
    (A.model g n X).surface (AC.complete_domain g n X) (A.model g n X).curves l
      (A.primitiveEquiv g n X gamma)).trans (A.length_eq g n X gamma)

theorem ambientPrimitiveClassEquiv_simple_iff (gamma : H.Primitive g n X) :
    H.simple gamma ↔ Set.InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (ambientPrimitiveClassEquiv A T AC X l gamma)).axis)
      (Ico 0 (Classes.length l.group (ambientPrimitiveClassEquiv A T AC X l gamma))) := by
  exact (AC.simple_iff g n X gamma).trans
    (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff (A.model g n X)
      (AC.complete_domain g n X) l (A.primitiveEquiv g n X gamma))

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem actual_short_core_preimage_simple
    (hf : OrbitSurface.area l.group univ ≠ ⊤) (c : Classes.Primitive l.group)
    (hc : c ∈ shortCoreClasses l.group hf) :
    H.simple ((ambientPrimitiveClassEquiv A T AC X l).symm c) := by
  apply (ambientPrimitiveClassEquiv_simple_iff A T AC X l _).mpr
  rw [Equiv.apply_symm_apply]
  apply raw_short_axis_injOn l.group (Classes.representative l.group c)
  have hlen := (mem_shortCoreClasses l.group hf c).mp hc
  change Classes.length l.group c < 1 / 2
  simpa only [epsilon, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hlen

include AC in
theorem actual_inverse_core_le_simple_sum (hf : OrbitSurface.area l.group univ ≠ ⊤) :
    inverseShortCoreSum l.group hf ≤ simpleInverseSum (H := H) X (2 * epsilon) := by
  classical
  let e := ambientPrimitiveClassEquiv A T AC X l
  let pre := (shortCoreClasses l.group hf).map e.symm.toEmbedding
  have hpre : pre ⊆ simpleLengthFamily (H := H) X (2 * epsilon) := by
    intro gamma hg
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hg
    apply (mem_simpleLengthFamily (H := H) X (2 * epsilon) _).mpr
    refine ⟨?_, actual_short_core_preimage_simple A T AC X l hf c hc⟩
    have hl := ambientPrimitiveClassEquiv_length A T AC X l (e.symm c)
    have he : e (e.symm c) = c := e.apply_symm_apply c
    change Classes.length l.group (e (e.symm c)) = H.length (e.symm c) at hl
    rw [he] at hl
    change H.length (e.symm c) ≤ 2 * epsilon
    rw [← hl]
    exact ((mem_shortCoreClasses l.group hf c).mp hc).le
  have heq : inverseShortCoreSum l.group hf = ∑ gamma ∈ pre, 1 / H.length gamma := by
    unfold inverseShortCoreSum pre
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro c _
    have hl := ambientPrimitiveClassEquiv_length A T AC X l (e.symm c)
    change Classes.length l.group (e (e.symm c)) = H.length (e.symm c) at hl
    rw [e.apply_symm_apply c] at hl
    exact congrArg (fun ell : ℝ => 1 / ell) hl
  rw [heq]
  unfold simpleInverseSum
  exact Finset.sum_le_sum_of_subset_of_nonneg hpre
    (fun gamma _ _ => div_nonneg (by norm_num) (H.length_pos gamma).le)

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
