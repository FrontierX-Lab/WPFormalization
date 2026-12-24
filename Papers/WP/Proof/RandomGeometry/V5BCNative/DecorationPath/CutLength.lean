import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Envelope

/-! The actual finite marked-patch/selected-port length envelope is Borel.
It is finite REAL data, unchanged by every choice of attached children. -/
noncomputable section
set_option maxHeartbeats 200000
open MeasureTheory Set
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma measurable_sidePoint (a : Fin 3) : Measurable (sidePoint a) := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  fin_cases a <;> apply measurable_of_re_im <;> norm_num [sidePoint] <;> fun_prop

lemma measurable_triangleSide (a : Fin 3) : Measurable (triangleSide a) :=
  (measurable_sidePoint a).subtype_mk

lemma measurable_sideMidpoint (p : PatchShape) (i : InteriorIndex p) (a : Fin 3) :
    Measurable (fun x : Coordinates p.shape => sideMidpoint p x i a) :=
  (measurable_triangleSide a).comp (measurable_interiorCentre p i a)

lemma measurable_referencePoint (p : PatchShape) (i : InteriorIndex p) :
    Measurable (fun x : Coordinates p.shape => referencePoint p x i) := measurable_sideMidpoint p i 0

lemma measurable_reference_joint (p : PatchShape) :
    Measurable (fun q : Coordinates p.shape × InteriorIndex p => referencePoint p q.1 q.2) :=
  measurable_from_prod_countable_left fun i => measurable_referencePoint p i

lemma measurable_legSum (p : PatchShape) : Measurable (legSum p) := by
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro a _
  exact (measurable_subtype_coe.comp (measurable_referencePoint p i)).dist
    (measurable_subtype_coe.comp (measurable_sideMidpoint p i a))

lemma portTrianglePoint_eq_midpoint (p : PatchShape) (x : Coordinates p.shape)
    (hp : 0<associatedCount p) (j : BlackPort p) :
    portTrianglePoint p x hp j=sideMidpoint p x (portInterior p hp j) (portSide p j) := by
  unfold portTrianglePoint sideMidpoint
  rw [actual_interior_centre]

lemma measurable_portTrianglePoint (p : PatchShape) (hp : 0<associatedCount p) (j : BlackPort p) :
    Measurable (fun x : Coordinates p.shape => portTrianglePoint p x hp j) := by
  simp_rw [portTrianglePoint_eq_midpoint]
  exact measurable_sideMidpoint p (portInterior p hp j) (portSide p j)

lemma measurable_mark_index (p : PatchShape) : Measurable (fun m : PatchRootMark p => m.1) := by
  exact WP.V5.BC.measurable_sigma_sections _ fun _ => measurable_const

lemma measurable_mark_point (p : PatchShape) : Measurable (fun m : PatchRootMark p => m.2.2) := by
  exact WP.V5.BC.measurable_sigma_sections _ fun _ => measurable_snd

lemma measurable_decorationLength (p : PatchShape) (hp : 0<associatedCount p) (j : BlackPort p) :
    Measurable (fun q : Coordinates p.shape × PatchRootMark p => decorationLength p q.1 q.2 hp j) := by
  unfold decorationLength
  have hmark : Measurable (fun q : Coordinates p.shape × PatchRootMark p => q.2.2.2.val) :=
    measurable_subtype_coe.comp ((measurable_mark_point p).comp measurable_snd)
  have hix : Measurable (fun q : Coordinates p.shape × PatchRootMark p => (q.1,q.2.1)) :=
    (measurable_fst : Measurable (Prod.fst : Coordinates p.shape × PatchRootMark p → Coordinates p.shape)).prodMk
      ((measurable_mark_index p).comp
        (measurable_snd : Measurable (Prod.snd : Coordinates p.shape × PatchRootMark p → PatchRootMark p)))
  have href0 := (measurable_reference_joint p).comp hix
  have href := (measurable_subtype_coe : Measurable (Subtype.val : Triangle → ℍ)).comp href0
  have hleg : Measurable (fun q : Coordinates p.shape × PatchRootMark p =>
      (associatedCount p : ℝ)*(2*legSum p q.1)) :=
    measurable_const.mul (measurable_const.mul ((measurable_legSum p).comp measurable_fst))
  have hport : Measurable (fun q : Coordinates p.shape × PatchRootMark p =>
      dist (referencePoint p q.1 (portInterior p hp j)).val (portTrianglePoint p q.1 hp j).val) :=
    ((measurable_subtype_coe : Measurable (Subtype.val : Triangle → ℍ)).comp
      ((measurable_referencePoint p (portInterior p hp j)).comp measurable_fst)).dist
      ((measurable_subtype_coe : Measurable (Subtype.val : Triangle → ℍ)).comp
        ((measurable_portTrianglePoint p hp j).comp measurable_fst))
  simpa only [Function.comp_def] using ((hmark.dist href).fun_add hleg).fun_add hport

lemma mark_associatedCount_pos (p : PatchShape) (m : PatchRootMark p) : 0<associatedCount p := by
  let : Nonempty (InteriorIndex p) := ⟨m.1⟩
  exact Nat.card_pos

abbrev MarkedPatchPort := Σ p : PatchShape, Coordinates p.shape × PatchRootMark p × BlackPort p

def cutLength (d : MarkedPatchPort) : ℝ :=
  decorationLength d.1 d.2.1 d.2.2.1 (mark_associatedCount_pos d.1 d.2.2.1) d.2.2.2

lemma cutLength_nonneg (d : MarkedPatchPort) : 0≤cutLength d := decorationLength_nonneg _ _ _ _ _

lemma measurable_cutLength : Measurable cutLength := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  by_cases hp : 0<associatedCount p
  · change Measurable (fun q : Coordinates p.shape × PatchRootMark p × BlackPort p =>
      decorationLength p q.1 q.2.1 hp q.2.2)
    have hm : Measurable (fun q : (Coordinates p.shape × PatchRootMark p) × BlackPort p =>
        decorationLength p q.1.1 q.1.2 hp q.2) :=
      measurable_from_prod_countable_left fun j => measurable_decorationLength p hp j
    have hf : Measurable (Prod.fst : Coordinates p.shape × (PatchRootMark p × BlackPort p) → Coordinates p.shape) := measurable_fst
    have hs : Measurable (Prod.snd : Coordinates p.shape × (PatchRootMark p × BlackPort p) → PatchRootMark p × BlackPort p) := measurable_snd
    have hmf : Measurable (Prod.fst : PatchRootMark p × BlackPort p → PatchRootMark p) := measurable_fst
    have hmj : Measurable (Prod.snd : PatchRootMark p × BlackPort p → BlackPort p) := measurable_snd
    have hall := (hf.prodMk (hmf.comp hs)).prodMk (hmj.comp hs)
    have hcomp := hm.comp hall
    simpa only [Function.comp_def] using hcomp
  · let : IsEmpty (Coordinates p.shape × PatchRootMark p × BlackPort p) :=
      ⟨fun q => hp (mark_associatedCount_pos p q.2.1)⟩
    exact measurable_of_empty _

/-- ACTUAL common finite decoration envelope, simultaneously for every
finite/infinite completion with the original fixed chain-metric regularity. -/
theorem actual_common_decoration_distance_bound (g : GraftedData) (R : GraftMetricRegularity g)
    (hx : PatchCutRules g.patch g.angles) (j : BlackPort g.patch) :
    dist (graftedAreaRoot g R) (graftProjection g R (portChildPoint g j))≤
      cutLength ⟨g.patch,(g.angles,g.mark,j)⟩ :=
  actual_root_to_cutpoint_le_envelope g R hx (mark_associatedCount_pos g.patch g.mark) j

/-- The hypothesis is the existing actual angular patch cell, including
strictness and the proved interior/boundary cut conventions. -/
theorem actual_cell_decoration_distance_bound (g : GraftedData) (R : GraftMetricRegularity g)
    (hc : BlobPatchCell g.patch g.angles) (j : BlackPort g.patch) :
    dist (graftedAreaRoot g R) (graftProjection g R (portChildPoint g j))≤
      cutLength ⟨g.patch,(g.angles,g.mark,j)⟩ :=
  actual_common_decoration_distance_bound g R hc.2.2 j

/-- BOTH arbitrary completions are bounded by the SAME literal finite
marked-patch length envelope. There is no requested coupling as a premise. -/
theorem actual_two_completions_common_length (p : PatchShape) (x : Coordinates p.shape)
    (m : PatchRootMark p) (hc : BlobPatchCell p x) (j : BlackPort p)
    (c₁ c₂ : BlackPort p → Code)
    (R₁ : GraftMetricRegularity ⟨p,x,m,c₁⟩) (R₂ : GraftMetricRegularity ⟨p,x,m,c₂⟩) :
    dist (graftedAreaRoot ⟨p,x,m,c₁⟩ R₁)
      (graftProjection ⟨p,x,m,c₁⟩ R₁ (portChildPoint ⟨p,x,m,c₁⟩ j))≤cutLength ⟨p,(x,m,j)⟩ ∧
    dist (graftedAreaRoot ⟨p,x,m,c₂⟩ R₂)
      (graftProjection ⟨p,x,m,c₂⟩ R₂ (portChildPoint ⟨p,x,m,c₂⟩ j))≤cutLength ⟨p,(x,m,j)⟩ :=
  ⟨actual_cell_decoration_distance_bound _ R₁ hc j,actual_cell_decoration_distance_bound _ R₂ hc j⟩

end WP.V5.Brownian.BC.DecorationPath
