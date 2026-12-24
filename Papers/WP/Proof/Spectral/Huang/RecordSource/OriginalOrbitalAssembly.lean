import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalTypedCarrierExhaustion
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleOrbitalIntegral

/-! Exact original orbital integration assembled from the physical simple
and fixed-type nonsimple productions without a supplied total formula. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Spectral.SimpleOneEdge
open scoped BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top) {g n : ℕ}

open scoped _root_.Classical in
theorem ambient_orbital_split (hSimple : ∀ (X : G.Moduli g n (fun _ => 0))
    (α : H.Primitive g n X), H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (X : G.Moduli g n (fun _ => 0)) (f : ℝ → ℝ) (T : ℝ) :
    huangPrimitiveOrbital H X f T = originalSimpleOrbital H X f T +
      nonsimpleOrbital (A.model g n X) f T := by
  let B := A.model g n X
  let e := A.primitiveEquiv g n X
  let V (x : ℝ) := ∑ ν ∈ Finset.Icc 1 ⌊T / x⌋₊, x * f ((ν : ℝ) * x) / Real.sinh ((ν : ℝ) * x / 2)
  change (∑ α ∈ H.shortPrimitive X T, V (H.length α)) =
    (∑ α ∈ (H.shortPrimitive X T).filter H.simple, V (H.length α)) +
    (∑ α ∈ (B.curves.short T).filter (fun α => ¬SimpleTrace B α), V (B.curves.length α))
  rw [← Finset.sum_filter_add_sum_filter_not (H.shortPrimitive X T) H.simple]
  congr 1
  apply Finset.sum_equiv e
  · intro α
    simp only [Finset.mem_filter, H.mem_shortPrimitive, B.curves.mem_short]
    change (H.length α ≤ T ∧ ¬H.simple α) ↔
      (B.curves.length (e α) ≤ T ∧ ¬SimpleTrace B (e α))
    exact and_congr (by rw [show B.curves.length (e α) = H.length α from A.length_eq g n X α])
      (not_congr (hSimple X α))
  · intro α _
    rw [show B.curves.length (e α) = H.length α from A.length_eq g n X α]

set_option maxHeartbeats 0 in
-- The assembly combines the original simple and nonsimple branch formulas.
open scoped _root_.Classical in
include MI N in
/-- The source aggregate of (J.14)–(J.15) below the exact one-component
cutoff. All component summands are on the same original WP sample. The
older `HuangCarrierGeometry.exact_orbital_formula` field is not needed. -/
theorem actual_original_orbital_formula_of_native_cuts_stable (hg : 1 ≤ g) (hs : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (hSimple : ∀ (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
      H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hThreshold : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2)) :
    Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n) ∧
    huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n f +
      ∑ q : HuangCarrierTypes T,
        huangCarrierIntegral G M g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T := by
  obtain ⟨hSimpleInt, hSimpleEq⟩ :=
    actual_original_simple_orbital_integral_J14_stable Top MI hg hs h11 h20 f T B hf
  let Y (q : HuangCarrierTypes T) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
    originalWPFixedCarrierOrbital A hcA W₀ hs q.val.1 q.val.2.1 q.val.2.2 f T X
  have hLaw (q : HuangCarrierTypes T) : Integrable (Y q) (wpProbability G g n) ∧
      (∫ X, Y q X ∂wpProbability G g n) =
        huangCarrierIntegral G M g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T :=
    original_wp_fixed_carrier_integral_J15 A hcA W₀ Slices M N Top hs h20
      q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 q.property.1 f T B hf
  have hInt : Integrable (fun X => ∑ q, Y q X) (wpProbability G g n) :=
    integrable_finsetSum _ (fun _ _ => (hLaw _).1)
  have hPoint : (fun X => huangPrimitiveOrbital H X f T) =
      fun X => originalSimpleOrbital H X f T + ∑ q, Y q X := by
    funext X
    rw [ambient_orbital_split A hSimple X f T,
      actual_nonsimple_orbital_eq_printed_types A hcA W₀ hs f T hThreshold X]
  refine ⟨hPoint ▸ hSimpleInt.add hInt, ?_⟩
  unfold huangOrbitalExpectation
  rw [hPoint, integral_add hSimpleInt hInt, hSimpleEq, integral_finsetSum _ (fun q _ => (hLaw q).1)]
  congr 1
  exact Finset.sum_congr rfl (fun q _ => (hLaw q).2)

open scoped _root_.Classical in
include MI N in
theorem actual_original_orbital_formula_of_native_cuts (hg : 3 ≤ g)
    (hSimple : ∀ (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
      H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hThreshold : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2)) :
    Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n) ∧
    huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n f +
      ∑ q : HuangCarrierTypes T,
        huangCarrierIntegral G M g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T := by
  have h11 : (g, n) ≠ (1, 1) := fun h => by
    have : g = 1 := congrArg Prod.fst h
    omega
  have h20 : (g, n) ≠ (2, 0) := fun h => by
    have : g = 2 := congrArg Prod.fst h
    omega
  exact actual_original_orbital_formula_of_native_cuts_stable A hcA W₀ Slices M N Top MI
    (by omega) (by unfold Stable; omega) h11 h20 hSimple f T B hf hThreshold

end WP.V5.Spectral.TypedCarrier
