import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobVertexPartition
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.PatchShapeEquiv

/-! Literal finite blob angle cells and the native root-patch measure. The
possible red root port is kept distinct from an artificial incoming black
stub. Physical pieces are the actual interior indices only. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

instance patchShape_countable : Countable PatchShape :=
  Countable.of_equiv (Σ s : Shape, Option (LeafIndex s)) patchShapeEquiv.symm
instance : MeasurableSpace PatchShape := ⊤
instance : MeasurableSingletonClass PatchShape := ⟨fun _ => trivial⟩

def RootPortRed (p : PatchShape) : Prop := p.redLeaf = some (Sum.inl ())
open Classical in
def patchIncomingType (p : PatchShape) : ℝ := if RootPortRed p then 0 else Real.pi/2

theorem patchIncomingType_bounds (p : PatchShape) : patchIncomingType p ∈ Ico 0 Real.pi := by
  unfold patchIncomingType
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

/-- Replace neither boundary stubs nor the optional red puncture by each
other. Edges inside the patch are uncut; every edge to a removed black stub
is an actual BC cut edge. Nil with no red leaf has no physical piece and is
excluded, giving B_1^(0)=B_2^(0)=0 in the native size convention. -/
def BlobPatchCell (p : PatchShape) (x : Coordinates p.shape) : Prop :=
  let c : Code := .inl ⟨p.shape,x⟩
  let E := vertexIndexEquiv ⟨p.shape,x⟩
  StrictAdmissible (patchIncomingType p) p.shape x ∧
  0 < associatedCount p ∧
  (∀ (v w : VertexIndex p.shape) (j k : Fin 3),
    Paired c (E v) j (E w) k →
      (IsInterior p v ∧ IsInterior p w → ¬ CutPair c (E v) j (E w) k) ∧
      (IsInterior p v ∧ ¬ IsInterior p w → CutPair c (E v) j (E w) k) ∧
      (¬ IsInterior p v ∧ IsInterior p w → CutPair c (E v) j (E w) k))

def patchCellMeasure (p : PatchShape) : Measure (Coordinates p.shape) :=
  (angleVolume p.shape).restrict {x | BlobPatchCell p x}

def patchAngularVolume (p : PatchShape) : ℝ≥0∞ := patchCellMeasure p univ

abbrev RootBlobSeed := Σ p : PatchShape, Coordinates p.shape

def ordinaryQ : ℝ := Fcrit (Real.pi/2)

/-- K is the number of actual black ports. K=1 is possible. The exponent
K−2 is INT, deliberately not truncated natural subtraction. -/
def patchWeight (p : PatchShape) : ℝ≥0∞ :=
  ENNReal.ofReal (xiCrit ^ redBit p * ordinaryQ ^ ((blackPorts p : ℤ) - 2))

/-- Native finite patch weight, rooted at ANY polygon side. The additional
red-root cases are present as actual cells; no arbitrary (K+1)/K correction
is inserted into the cell measure or a desired law field. -/
def rootPatchMeasure : Measure RootBlobSeed :=
  Measure.sum (fun p : PatchShape => patchWeight p • (patchCellMeasure p).map (Sigma.mk p))

def biasedRootPatchMeasure : Measure RootBlobSeed :=
  rootPatchMeasure.withDensity (fun d => ENNReal.ofReal (rootBias d.1))

/-- The bounded nonnegative ordinary BC degree bias is absorbed into this
literal normalized finite root decoration seed. Its positive/finite mass and
identification with the actual area-root recipe must be established; they
are not definition fields or assumed v5 conclusions. -/
def rootPatchQ : Measure RootBlobSeed :=
  (biasedRootPatchMeasure univ)⁻¹ • biasedRootPatchMeasure

theorem measurable_rootBias : Measurable (fun d : RootBlobSeed => ENNReal.ofReal (rootBias d.1)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape => ENNReal.ofReal (rootBias p))
  exact measurable_const

theorem no_interior_patch_empty (p : PatchShape) (hp : associatedCount p = 0) :
    {x | BlobPatchCell p x} = ∅ := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact (Nat.ne_of_gt h.2.1) hp

theorem no_interior_patch_measure_zero (p : PatchShape) (hp : associatedCount p = 0) :
    patchCellMeasure p = 0 := by
  rw [patchCellMeasure, no_interior_patch_empty p hp, Measure.restrict_empty]

theorem patch_nil_no_red_zero : patchCellMeasure ⟨.nil,none⟩ = 0 := by
  apply no_interior_patch_measure_zero
  rw [associatedCount_eq]
  rfl

theorem rootPatchQ_probability (h0 : biasedRootPatchMeasure univ ≠ 0)
    (ht : biasedRootPatchMeasure univ ≠ ∞) : IsProbabilityMeasure rootPatchQ := by
  constructor
  rw [rootPatchQ, Measure.smul_apply]
  exact ENNReal.inv_mul_cancel h0 ht

end WP.V5.Brownian.BC.VertexRoot
