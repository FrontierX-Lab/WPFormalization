import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Mathlib.Data.Fintype.Perm

/-! BC's full finite WP law on the existing FN/orbifold source. The labelled
measure constant and exact N=n−1 index are explicit. No v5 opening-angle
coordinate change, new area bias, normalization estimate, or limit is assumed. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory Set
namespace WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.External.HyperbolicPacking

def finiteCellSum (N : ℕ) : Measure FiniteTree :=
  Measure.sum (fun s : Shape => if s.numLeaves = N then
    (cellMeasure 0 s).map (Sigma.mk s) else 0)

theorem finiteCellSum_mass (N : ℕ) : finiteCellSum N univ = treeCoefficient N 0 := by
  rw [finiteCellSum, Measure.sum_apply _ MeasurableSet.univ, treeCoefficient]
  congr 1
  funext s
  split_ifs <;> simp [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ]

instance instMeasurableSpacePermFin_wPFormalization (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
instance instMeasurableSingletonClassPermFin_wPFormalization (N : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ => trivial⟩

def labelledCellSum (N : ℕ) : Measure (FiniteTree × Equiv.Perm (Fin N)) :=
  (finiteCellSum N).prod Measure.count

def labelledChartConstant (N : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (N-1)
def unlabelledChartConstant (N : ℕ) : ℝ≥0∞ := labelledChartConstant N * N.factorial

/-- Actual cusp order: root 0; N nonroot leaves 1,...,N; origin N+1.
Only the N nonroot cusp labels are permuted by the native labelled encoding. -/
def labelMap (N : ℕ) (p : Equiv.Perm (Fin N)) (j : Fin (N+2)) : Fin (N+2) :=
  if h0 : j.val = 0 then 0 else
  if hlast : j.val = N+1 then ⟨N+1, by omega⟩ else
    let i : Fin N := ⟨j.val-1, by have := j.isLt; omega⟩
    let q := p i
    ⟨q.val+1, by have := q.isLt; omega⟩

universe u v w
variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
open WP.V5.Local.Joint

/-- Independent BC Theorem 3, adapted to the same full fixed FN/orbifold
source, not just its total volume. An inhabitant and the native EP-coordinate
adaptation remain explicit classical/representation work.

For N nonroot leaves, BC n=N+1, hence the labelled chart factor 2^(N−1).
The forget-label factor is N!, never (N+1)!. Both actual deck and labelled
peripheral identifications are required, so encoding is not an arbitrary
measure-preserving map into angle cells. -/
structure ClassicalFiniteWPDictionary (B : SourceBundle A hcomplete)
    (N : ℕ) (hs : WP.Stable 0 (N+2))
    (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) where
  encode : G.Moduli 0 (N+2) (fun _ => 0) → FiniteTree × Equiv.Perm (Fin N)
  measurable_encode : Measurable encode
  geometry_ae : ∀ᵐ X ∂G.wpMeasure 0 (N+2) (fun _ => 0),
    ∃ ht : Common.StrictAdmissible 0 (encode X).1.1 (encode X).1.2,
      ∃ hN : (encode X).1.1.numLeaves = N,
      ∃ a : PSL2,
        (∀ g : PSL2, g ∈ Deck (B.group 0 (N+2) hs X) ↔
          a * g * a⁻¹ ∈ holonomyGroup (F.realize ⟨(encode X).1, ht⟩).geometry.atlas) ∧
        ∀ j : Fin (N+2), ∃ b : PSL2,
          b ∈ holonomyGroup (F.realize ⟨(encode X).1, ht⟩).geometry.atlas ∧
          a * ((W.sourceCusps X).peripheral.generator j : PSL2) * a⁻¹ =
            b * ((F.realize ⟨(encode X).1, ht⟩).cusps.peripheral.generator
              (Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (encode X).2 j)) : PSL2) * b⁻¹
  labelled_pushforward :
    (G.wpMeasure 0 (N+2) (fun _ => 0)).map encode =
      labelledChartConstant N • labelledCellSum N

theorem labelledCellSum_forget (N : ℕ) :
    (labelledCellSum N).map Prod.fst = (N.factorial : ℝ≥0∞) • finiteCellSum N := by
  rw [labelledCellSum, Measure.map_fst_prod]
  congr 1
  simp [Measure.count_apply_finite, Fintype.card_perm]

theorem ClassicalFiniteWPDictionary.unlabelled_pushforward
    {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    (G.wpMeasure 0 (N+2) (fun _ => 0)).map (fun X => (D.encode X).1) =
      unlabelledChartConstant N • finiteCellSum N := by
  rw [show (fun X => (D.encode X).1) = Prod.fst ∘ D.encode by rfl,
    ← Measure.map_map measurable_fst D.measurable_encode, D.labelled_pushforward,
    Measure.map_smul _ measurable_fst.aemeasurable, labelledCellSum_forget, smul_smul]
  rfl

theorem ClassicalFiniteWPDictionary.wp_mass
    {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    G.wpMeasure 0 (N+2) (fun _ => 0) univ =
      unlabelledChartConstant N * treeCoefficient N 0 := by
  have he := congrArg (fun m : Measure FiniteTree => m univ) D.unlabelled_pushforward
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul, finiteCellSum_mass] at he
  exact he

theorem ClassicalFiniteWPDictionary.normalized_tree_law
    {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    (WP.External.wpProbability G 0 (N+2)).map (fun X => (D.encode X).1) =
      fixedSizeTreeMeasure 0 N := by
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  have hC0 : unlabelledChartConstant N ≠ 0 := by
    simp [unlabelledChartConstant, labelledChartConstant, Nat.factorial_ne_zero]
  have hCt : unlabelledChartConstant N ≠ ∞ := by
    unfold unlabelledChartConstant labelledChartConstant
    finiteness
  rw [WP.External.wpProbability, Measure.map_smul _ hm.aemeasurable,
    D.unlabelled_pushforward, D.wp_mass, smul_smul]
  change ((unlabelledChartConstant N * treeCoefficient N 0)⁻¹ *
    unlabelledChartConstant N) • finiteCellSum N =
      (treeCoefficient N 0)⁻¹ • finiteCellSum N
  rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt)]
  rw [mul_assoc, mul_comm (treeCoefficient N 0)⁻¹ (unlabelledChartConstant N),
    ← mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, one_mul]

end WP.V5.Brownian.BC.Geometry
