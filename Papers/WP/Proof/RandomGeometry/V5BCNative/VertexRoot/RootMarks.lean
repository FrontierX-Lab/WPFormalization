import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells

/-! The actual complete finite root decoration: all patch angles, one actual
interior red-tree vertex, its cyclic corner, and H²-area point in that ideal
triangle. The continuous angles are product coordinates, never a discrete
sigma index. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

instance (p : PatchShape) : MeasurableSpace (InteriorIndex p) := ⊤
instance (p : PatchShape) : MeasurableSingletonClass (InteriorIndex p) := ⟨fun _ => trivial⟩

def interiorDegree (p : PatchShape) : InteriorIndex p → ℕ :=
  Sum.elim (fun _ => 3) (fun _ => 1)

theorem interiorDegree_pos (p : PatchShape) (i : InteriorIndex p) : 0 < interiorDegree p i := by
  cases i <;> norm_num [interiorDegree]

abbrev PatchRootMark (p : PatchShape) :=
  Σ i : InteriorIndex p, Fin (interiorDegree p i) × Triangle
abbrev RootDecoration := Σ p : PatchShape, Coordinates p.shape × PatchRootMark p

def uniformInterior (p : PatchShape) : Measure (InteriorIndex p) :=
  (associatedCount p : ℝ≥0∞)⁻¹ • Measure.count

def interiorCornerLaw (p : PatchShape) (i : InteriorIndex p) :
    Measure (Fin (interiorDegree p i)) :=
  (interiorDegree p i : ℝ≥0∞)⁻¹ • Measure.count

theorem interiorCornerLaw_probability (p : PatchShape) (i : InteriorIndex p) :
    IsProbabilityMeasure (interiorCornerLaw p i) := by
  constructor
  rw [interiorCornerLaw, Measure.smul_apply, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt (interiorDegree_pos p i)))
    (ENNReal.natCast_ne_top _)

def attachInteriorCornerPoint (p : PatchShape) (i : InteriorIndex p) :
    Measure (PatchRootMark p) :=
  ((interiorCornerLaw p i).prod triangleProbability).map (Sigma.mk i)

theorem attachInteriorCornerPoint_probability (p : PatchShape) (i : InteriorIndex p) :
    IsProbabilityMeasure (attachInteriorCornerPoint p i) := by
  letI := interiorCornerLaw_probability p i
  letI := triangleProbability_probability
  unfold attachInteriorCornerPoint
  have hi : Measurable (fun q : Fin (interiorDegree p i) × Triangle =>
      (⟨i,q⟩ : PatchRootMark p)) :=
    WP.V5.BC.measurable_sigma_inclusion i
  exact (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance

def patchRootMarkMeasure (p : PatchShape) : Measure (PatchRootMark p) :=
  (uniformInterior p).bind (attachInteriorCornerPoint p)

theorem patchRootMarkMeasure_mass (p : PatchShape) :
    patchRootMarkMeasure p univ = (uniformInterior p) univ := by
  rw [patchRootMarkMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_of_countable _).aemeasurable]
  have he : (fun i => attachInteriorCornerPoint p i univ) = fun _ => (1 : ℝ≥0∞) := by
    funext i
    letI := attachInteriorCornerPoint_probability p i
    exact measure_univ
  rw [he, lintegral_one]

theorem uniformInterior_mass (p : PatchShape) :
    uniformInterior p univ = if associatedCount p = 0 then 0 else 1 := by
  rw [uniformInterior, Measure.smul_apply, Measure.count_univ]
  rw [ENat.card_eq_coe_natCard]
  change (associatedCount p : ℝ≥0∞)⁻¹ * (associatedCount p : ℝ≥0∞) = _
  by_cases h : associatedCount p = 0
  · rw [if_pos h, h]
    simp
  · rw [if_neg h]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top _)

instance patchRootMarkMeasure_finite (p : PatchShape) : IsFiniteMeasure (patchRootMarkMeasure p) :=
  ⟨by rw [patchRootMarkMeasure_mass, uniformInterior_mass]; split_ifs <;> norm_num⟩

/-- Attach marks to the SAME coordinates of the actual finite blob seed. -/
def attachRootMark (d : RootBlobSeed) : Measure RootDecoration :=
  (patchRootMarkMeasure d.1).map (fun m => ⟨d.1,(d.2,m)⟩)

theorem measurable_attachRootMark : Measurable attachRootMark := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmk : Measurable (fun q : Coordinates p.shape × PatchRootMark p =>
      (⟨p,q⟩ : RootDecoration)) := WP.V5.BC.measurable_sigma_inclusion p
  have hm := measurable_measure_prodMk_left (ν := patchRootMarkMeasure p) (hA.preimage hmk)
  convert hm using 1
  funext x
  change ((patchRootMarkMeasure p).map (fun m => (⟨p,(x,m)⟩ : RootDecoration))) A = _
  have hf : Measurable (fun m : PatchRootMark p => (⟨p,(x,m)⟩ : RootDecoration)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hf hA]
  rfl

def rootDecorationQ : Measure RootDecoration := rootPatchQ.bind attachRootMark

theorem measurable_rootDecorationK :
    Measurable (fun d : RootDecoration => (blackPorts d.1 : ℝ≥0∞)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p => (blackPorts p : ℝ≥0∞))
  exact measurable_const

def expectedChildren : ℝ≥0∞ := ∫⁻ d, (blackPorts d.1 : ℝ≥0∞) ∂rootDecorationQ

/-- The v5 limiting finite root seed is the literal K-size bias of q. Its
identification with the published infinite area-root recipe is proof work,
not a source field or a newly assumed limit conclusion. -/
def sizeBiasedRootQ : Measure RootDecoration :=
  expectedChildren⁻¹ • rootDecorationQ.withDensity (fun d => (blackPorts d.1 : ℝ≥0∞))

end WP.V5.Brownian.BC.VertexRoot
