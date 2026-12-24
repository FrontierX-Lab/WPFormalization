import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularPatchReflection
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.Support

/-! The genuine angular law of an outgoing physical label is symmetric in the
black degree and outgoing black rank, allowing both red decorations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open Common MeasureTheory Set VertexRoot CodeCoordinates HeadBlob CutRootComparison RedSlots
open WP.V5.Brownian.BC.Geometry

/-- The actual boundary port read at a given planar rank. -/
def angularLeafAtRank (s : Shape) (r : ℕ) : LeafIndex s :=
  (leafOrder s).symm ⟨r % (s.numLeaves + 1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem angularLeafAtRank_rank (s : Shape) (r : ℕ) (h : r ≤ s.numLeaves) :
    (leafOrder s (angularLeafAtRank s r)).val = r := by
  have hr : r < s.numLeaves + 1 := by omega
  simp only [angularLeafAtRank, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hr]

/-- Signed physical label at the outgoing port of the given planar rank. -/
def angularLabelAtRank (r : ℕ) (d : RootBlobSeed) : ℝ :=
  angularLeafLabel d.1.shape d.2 (angularLeafAtRank d.1.shape r)

theorem measurable_angularLabelAtRank (r : ℕ) : Measurable (angularLabelAtRank r) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun x : Coordinates p.shape => angularLabelAtRank r ⟨p,x⟩)
  cases h : angularLeafAtRank p.shape r with
  | inl u =>
    have he : (fun x : Coordinates p.shape => angularLabelAtRank r ⟨p,x⟩) = fun _ => 0 := by
      funext x
      change angularLeafLabel p.shape x (angularLeafAtRank p.shape r) = 0
      rw [h]
      rfl
    rw [he]
    exact measurable_const
  | inr j =>
    let a := nodeAddress p.shape (embedLeafNode p.shape j)
    let c (x : Coordinates p.shape) : Code := .inl ⟨p.shape,x⟩
    have hc : Measurable c :=
      measurable_inl.comp (WP.V5.BC.measurable_sigma_inclusion p.shape)
    have he : (fun x : Coordinates p.shape => angularLabelAtRank r ⟨p,x⟩) =
        (fun x => ((trace (c x) a).map Prod.snd).getD 0) := by
      funext x
      change angularLeafLabel p.shape x (angularLeafAtRank p.shape r) =
        ((traceFrom (c x) (.finite (decode p.shape x),0) a).map Prod.snd).getD 0
      rw [h,traceFrom_angularLeafNodeLabel]
      simp [angularLeafLabel]
    rw [he]
    exact (measurable_trace_label a).comp hc

private def angularPatchReverse (r : ℕ) (d : RootBlobSeed) : RootBlobSeed :=
  reflectedRootBlob ((successorRootBlob^[r]) d)

private theorem angularPatchReverse_numLeaves (r : ℕ) (d : RootBlobSeed) :
    (angularPatchReverse r d).1.shape.numLeaves = d.1.shape.numLeaves := by
  change (reflectedShape ((successorRootBlob^[r]) d).1.shape).numLeaves = _
  rw [reflectedShape_numLeaves, angularRootRotation_numLeaves]

private theorem angularPatchReverse_measurePreserving (r : ℕ) :
    MeasurePreserving (angularPatchReverse r) rootPatchMeasure rootPatchMeasure :=
  reflectedRootBlob_measurePreserving.comp (angularRootRotation_measurePreserving r)

private theorem angularLabelAtRank_reverse (r : ℕ) (d : RootBlobSeed)
    (hr : 0 < r) (hsize : r ≤ d.1.shape.numLeaves) (hx : StrictAdmissible 0 d.1.shape d.2) :
    angularLabelAtRank r (angularPatchReverse r d) = -angularLabelAtRank r d := by
  let e := (successorRootBlob^[r]) d
  let j := angularLeafAtRank d.1.shape r
  have hj : (leafOrder d.1.shape j).val = r := angularLeafAtRank_rank _ _ hsize
  have hneg := (angularRootRotation_at_port_reverses_label d hx j)
  dsimp only at hneg
  have hlabel := hneg.2
  rw [show (leafOrder d.1.shape j).val = r from hj] at hlabel
  let i := angularRotatedLeaf r d (Sum.inl ())
  have hi : (leafOrder e.1.shape i).val = d.1.shape.numLeaves + 1 - r := by
    have h := angularRotatedLeaf_rank_wrap r d (Sum.inl ()) (by
      rw [leafOrder_incoming]; exact hr) hsize
    simpa only [leafOrder_incoming,Nat.add_zero] using h
  have href := reflectedLeafEquiv_rank e.1.shape i
  have he : e.1.shape.numLeaves = d.1.shape.numLeaves := angularRootRotation_numLeaves r d
  have hi0 : (leafOrder e.1.shape i).val ≠ 0 := by omega
  simp only [hi0, ↓reduceIte] at href
  have hRev : (leafOrder (reflectedShape e.1.shape) (reflectedLeafEquiv e.1.shape i)).val = r := by
    omega
  have htarget : angularLeafAtRank (reflectedShape e.1.shape) r =
      reflectedLeafEquiv e.1.shape i := by
    apply (leafOrder (reflectedShape e.1.shape)).injective
    apply Fin.ext
    rw [angularLeafAtRank_rank _ _ (by rw [reflectedShape_numLeaves]; omega),hRev]
  change angularLeafLabel (reflectedShape e.1.shape) (reflectedCoordinates e.1.shape e.2)
      (angularLeafAtRank (reflectedShape e.1.shape) r) = -angularLeafLabel d.1.shape d.2 j
  rw [htarget,reflectedLeafEquiv_label]
  exact hlabel

def angularRedRank (p : PatchShape) : Option ℕ :=
  p.redLeaf.map fun i => (leafOrder p.shape i).val

private theorem angularPatchReverse_redRank (r : ℕ) (d : RootBlobSeed)
    (hsize : r ≤ d.1.shape.numLeaves) :
    angularRedRank (angularPatchReverse r d).1 = (angularRedRank d.1).map (fun t =>
      if t ≤ r then r - t else d.1.shape.numLeaves + 1 + r - t) := by
  let e := (successorRootBlob^[r]) d
  let f (j : LeafIndex d.1.shape) :=
    reflectedLeafEquiv e.1.shape (angularRotatedLeaf r d j)
  have he : e.1.shape.numLeaves = d.1.shape.numLeaves := angularRootRotation_numLeaves r d
  have hTransport : angularRedRank (angularPatchReverse r d).1 =
      d.1.redLeaf.map (fun j => (leafOrder (reflectedShape e.1.shape) (f j)).val) := by
    change (e.1.redLeaf.map (reflectedLeafEquiv e.1.shape)).map _ = _
    rw [angularRootRotation_redLeaf, Option.map_map, Option.map_map]
    rfl
  rw [hTransport]
  unfold angularRedRank
  rw [Option.map_map]
  congr 1
  funext j
  have ht := (leafOrder d.1.shape j).isLt
  have hR := reflectedLeafEquiv_rank e.1.shape (angularRotatedLeaf r d j)
  change (leafOrder (reflectedShape e.1.shape) (f j)).val = _
  rw [hR]
  have hcases :
      (leafOrder e.1.shape (angularRotatedLeaf r d j)).val =
        if r ≤ (leafOrder d.1.shape j).val then (leafOrder d.1.shape j).val - r
        else d.1.shape.numLeaves + 1 + (leafOrder d.1.shape j).val - r := by
    split
    · rename_i h
      exact angularRotatedLeaf_rank_sub r d j h
    · rename_i h
      exact angularRotatedLeaf_rank_wrap r d j (by omega) hsize
  simp only [Function.comp_apply]
  rw [hcases]
  split_ifs <;> omega

def redBeforeRank (r : ℕ) (redRank : Option ℕ) : ℕ :=
  redRank.elim 0 fun t => if t < r then 1 else 0

/-- A fixed physical size and black degree, with black root and designated black
port, recording the latter's ordinary outgoing rank and allowing both red bits. -/
def angularBlackPortSlice (N K r i : ℕ) : Set RootBlobSeed :=
  {d | d.1.shape.numLeaves = N ∧ blackPorts d.1 = K ∧
    angularRedRank d.1 ≠ some 0 ∧ angularRedRank d.1 ≠ some r ∧
    r - redBeforeRank r (angularRedRank d.1) = i}

theorem measurableSet_angularBlackPortSlice (N K r i : ℕ) :
    MeasurableSet (angularBlackPortSlice N K r i) :=
  measurableSet_shapeEvent fun p => p.shape.numLeaves = N ∧ blackPorts p = K ∧
    angularRedRank p ≠ some 0 ∧ angularRedRank p ≠ some r ∧
    r - redBeforeRank r (angularRedRank p) = i

private theorem angularPatchReverse_blackPorts (r : ℕ) (d : RootBlobSeed) :
    blackPorts (angularPatchReverse r d).1 = blackPorts d.1 := by
  have hbit : redBit (angularPatchReverse r d).1 = redBit d.1 := by
    change redBit (reflectedPatch ((successorRootBlob^[r]) d).1) = redBit d.1
    unfold redBit reflectedPatch
    simp only [Option.isSome_map, angularRootRotation_redLeaf]
  have hn := angularPatchReverse_numLeaves r d
  have h₁ := blackPorts_redBit (angularPatchReverse r d).1
  have h₂ := blackPorts_redBit d.1
  rw [hbit, VertexRoot.totalDegree, leafIndex_card, hn] at h₁
  rw [VertexRoot.totalDegree, leafIndex_card] at h₂
  omega

private theorem angularPatchReverse_slice (N K r i : ℕ) (hr : 0 < r) (hNr : r ≤ N) :
    angularPatchReverse r ⁻¹' angularBlackPortSlice N K r i = angularBlackPortSlice N K r i := by
  ext d
  simp only [mem_preimage, angularBlackPortSlice, mem_ofPred_eq, angularPatchReverse_numLeaves,
    angularPatchReverse_blackPorts]
  by_cases hN : d.1.shape.numLeaves = N
  · have hsize : r ≤ d.1.shape.numLeaves := by omega
    rw [angularPatchReverse_redRank r d hsize]
    cases h : angularRedRank d.1 with
    | none => rfl
    | some t =>
      have ht : t ≤ d.1.shape.numLeaves := by
        unfold angularRedRank at h
        cases hred : d.1.redLeaf with
        | none => simp only [hred, Option.map_none, reduceCtorEq] at h
        | some j =>
          rw [hred, Option.map_some, Option.some.injEq] at h
          exact h ▸ Nat.le_of_lt_succ (leafOrder d.1.shape j).isLt
      simp only [Option.map_some, redBeforeRank, Option.elim]
      by_cases ht0 : t = 0
      · subst t
        simp
      by_cases htr : t = r
      · subst t
        simp
      by_cases hle : t ≤ r
      · have hpos : r - t ≠ 0 := by omega
        have hne : r - t ≠ r := by omega
        have hlt : r - t < r := by omega
        have hlt' : t < r := by omega
        simp [hle, hpos, hne, ht0, htr, hlt, hlt']
      · have hpos : d.1.shape.numLeaves + 1 + r - t ≠ 0 := by omega
        have hne : d.1.shape.numLeaves + 1 + r - t ≠ r := by omega
        have hlt : ¬d.1.shape.numLeaves + 1 + r - t < r := by omega
        have hlt' : ¬t < r := by omega
        simp [hle, hpos, hne, ht0, htr, hlt, hlt']
  · simp only [hN, false_and]

/-- The actual physical increment on a fixed outgoing black slot has the same
symmetry on every physical size and hence after mixing the optional red leaf. -/
theorem angularBlackPortSlice_label_symmetric (N K r i : ℕ) (hr : 0 < r) (hrN : r ≤ N) :
    let law :=
      (rootPatchMeasure.restrict (angularBlackPortSlice N K r i)).map (angularLabelAtRank r)
    law.map (fun x : ℝ => -x) = law := by
  dsimp only
  let μ := rootPatchMeasure.restrict (angularBlackPortSlice N K r i)
  let f := angularLabelAtRank r
  let φ := angularPatchReverse r
  have hφ : MeasurePreserving φ μ μ := by
    have h := (angularPatchReverse_measurePreserving r).restrict_preimage
      (measurableSet_angularBlackPortSlice N K r i)
    rw [angularPatchReverse_slice N K r i hr hrN] at h
    exact h
  have hf : Measurable f := measurable_angularLabelAtRank r
  have hAe : ((fun x : ℝ => -x) ∘ f) =ᵐ[μ] f ∘ φ := by
    have hCells : ∀ᵐ d ∂μ, BlobPatchCell d.1 d.2 :=
      ae_restrict_of_ae rootPatchMeasure_ae_blobCell
    filter_upwards [hCells, ae_restrict_mem (measurableSet_angularBlackPortSlice N K r i)]
      with d hd h
    have hs : d.1.shape.numLeaves = N := h.1
    exact (angularLabelAtRank_reverse r d hr (by omega) (strict_free _ _ _ hd.1)).symm
  calc
    (μ.map f).map (fun x : ℝ => -x) = μ.map ((fun x : ℝ => -x) ∘ f) :=
      Measure.map_map measurable_neg hf
    _ = μ.map (f ∘ φ) := Measure.map_congr hAe
    _ = (μ.map φ).map f := (Measure.map_map hf hφ.measurable).symm
    _ = μ.map f := by rw [hφ.map_eq]

/-- The actual angular increment measure when only the black degree and outgoing
black rank are fixed; both possible physical sizes and all red slots are retained. -/
def angularBlackOutgoingLabelMeasure (K i : ℕ) : Measure ℝ :=
  Measure.sum fun p : ℕ × ℕ =>
    if 0 < p.2 ∧ p.2 ≤ p.1 then
      (rootPatchMeasure.restrict (angularBlackPortSlice p.1 K p.2 i)).map (angularLabelAtRank p.2)
    else 0

theorem angularBlackOutgoingLabelMeasure_symmetric (K i : ℕ) :
    (angularBlackOutgoingLabelMeasure K i).map (fun x : ℝ => -x) =
      angularBlackOutgoingLabelMeasure K i := by
  unfold angularBlackOutgoingLabelMeasure
  rw [Measure.map_sum measurable_neg.aemeasurable]
  apply congrArg Measure.sum
  funext p
  split
  · rename_i hp
    exact angularBlackPortSlice_label_symmetric p.1 K p.2 i hp.1 hp.2
  · exact Measure.map_zero _

/-- The signed conditional mean is zero under the actual black rank law. -/
theorem angularBlackOutgoingLabelMeasure_mean_zero (K i : ℕ) :
    (∫ x : ℝ, x ∂angularBlackOutgoingLabelMeasure K i) = 0 := by
  let μ := angularBlackOutgoingLabelMeasure K i
  have h := integral_map (μ := μ) (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
  rw [show μ.map (fun x : ℝ => -x) = μ from angularBlackOutgoingLabelMeasure_symmetric K i] at h
  change (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, -x ∂μ at h
  rw [integral_neg] at h
  change (∫ x : ℝ, x ∂μ) = 0
  linarith


/-- The rotation to the named outgoing black port and reflection preserve
the actual optional red leaf, including its true bit. -/
private theorem angularPatchReverse_redBit (r : ℕ) (d : RootBlobSeed) :
    redBit (angularPatchReverse r d).1 = redBit d.1 := by
  change redBit (reflectedPatch ((successorRootBlob^[r]) d).1) = redBit d.1
  unfold redBit reflectedPatch
  simp only [Option.isSome_map,angularRootRotation_redLeaf]

/-- Exact sign symmetry persists after retaining the original red-leaf
bit together with the black degree and outgoing black rank. -/
theorem angularBlackPortSlice_redBit_label_symmetric (N K r i b : ℕ)
    (hr : 0 < r) (hrN : r ≤ N) :
    let S := angularBlackPortSlice N K r i ∩ {d : RootBlobSeed | redBit d.1 = b}
    let law := (rootPatchMeasure.restrict S).map (angularLabelAtRank r)
    law.map (fun x : ℝ => -x) = law := by
  intro S law
  let R := {d : RootBlobSeed | redBit d.1 = b}
  let μ := rootPatchMeasure.restrict S
  let f := angularLabelAtRank r
  let φ := angularPatchReverse r
  have hR : MeasurableSet R := measurableSet_shapeEvent fun p => redBit p = b
  have hS : MeasurableSet S := (measurableSet_angularBlackPortSlice N K r i).inter hR
  have hPre : φ ⁻¹' S = S := by
    change φ ⁻¹' (angularBlackPortSlice N K r i ∩ R) = _
    rw [preimage_inter,angularPatchReverse_slice N K r i hr hrN]
    have h : φ ⁻¹' R = R := by
      ext d
      change redBit (angularPatchReverse r d).1 = b ↔ redBit d.1 = b
      rw [angularPatchReverse_redBit]
    rw [h]
  have hφ : MeasurePreserving φ μ μ := by
    have h := (angularPatchReverse_measurePreserving r).restrict_preimage hS
    change MeasurePreserving φ (rootPatchMeasure.restrict (φ ⁻¹' S)) μ at h
    rw [hPre] at h
    exact h
  have hf : Measurable f := measurable_angularLabelAtRank r
  have hAe : ((fun u : ℝ => -u) ∘ f) =ᵐ[μ] f ∘ φ := by
    have hCells : ∀ᵐ d ∂μ, BlobPatchCell d.1 d.2 :=
      ae_restrict_of_ae rootPatchMeasure_ae_blobCell
    filter_upwards [hCells,ae_restrict_mem hS] with d hd h
    have hs : d.1.shape.numLeaves = N := h.1.1
    exact (angularLabelAtRank_reverse r d hr (by omega) (strict_free _ _ _ hd.1)).symm
  change (μ.map f).map (fun x : ℝ => -x) = μ.map f
  rw [Measure.map_map measurable_neg hf,Measure.map_congr hAe,
    ← Measure.map_map hf hφ.measurable,hφ.map_eq]

end WP.V5.Brownian.BC.CyclicReroot
