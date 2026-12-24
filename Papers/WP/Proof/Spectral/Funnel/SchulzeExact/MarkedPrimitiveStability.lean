import Papers.WP.Proof.Geometry.MarkedParabolicPants.UniformMovingPairProperness
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPrimitiveDeckCodes
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily
import Papers.WP.Proof.Spectral.Funnel.WaistBorel.FixedClasses

/-! The original marked primitive words have no changes of type except for
the distinguished pinching class. A true compact axis and properness of the
marked action rule out degeneration of every other class. -/

noncomputable section
set_option autoImplicit false

open Set Metric Topology
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- The common free group is identified with the same original subgroup,
including at the zero waist. -/
def originalWordEquiv (s : ℝ≥0) : FreeGroup Bool ≃* sourceGroup s :=
  MulEquiv.ofBijective (originalWordHom s) ⟨fun x y h =>
    normalized_pair_sourceHom_injective_at_endpoint _ (sourceParameter_le s)
      (congrArg Subtype.val h), fun g => by
        have hg := g.property
        change g.val ∈ twoParabolicSLGroup (sourceParameter s) at hg
        rw [twoParabolicSLGroup_eq_range] at hg
        obtain ⟨x,hx⟩ := hg
        exact ⟨x,Subtype.ext hx⟩⟩

@[simp] theorem originalWordEquiv_val (s : ℝ≥0) (g : FreeGroup Bool) :
    (originalWordEquiv s g).val = wordMatrix (s : ℝ) g := rfl

def markedUnitBlock (b : Bool) : FreeGroup Bool :=
  let m : ℤ := if b then 1 else -1
  blockElement (FreeGroup.of true) (FreeGroup.of false) (m,m)

theorem originalWordEquiv_unitBlock (s : ℝ≥0) (b : Bool) :
    originalWordEquiv s (markedUnitBlock b) = originalUnitBlock s b := by
  change originalWordHom s (markedUnitBlock b) = originalUnitBlock s b
  simp only [markedUnitBlock,originalUnitBlock,blockElement,map_mul,map_zpow,originalGenerator]

/-- A nonpinching primitive mark can be conjugated into the common
compact axis region using only the original representation. -/
theorem marked_hyperbolic_compact_conjugate {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (s : ℝ≥0) (g : FreeGroup Bool) (hg : NoPower g)
    (hUnit : ∀ b, ¬IsConj g (markedUnitBlock b))
    (hHyper : 2 < |Matrix.trace (wordMatrix (s : ℝ) g).val|) :
    ∃ x : FreeGroup Bool, IsConj g x ∧ HasCompactAxis (wordMatrix (s : ℝ) x) R := by
  let e := originalWordEquiv s
  have hHyper' : 2 < |Matrix.trace (e g).val.val| := hHyper
  rcases conjugate_original_axis_or_unit_block hR s (e g) hHyper'
      ((noPower_equiv_iff e g).mpr hg) with ⟨k,hConj,hAxis⟩ | ⟨b,hConj⟩
  · let x := e.symm k
    have hX : IsConj g x := by
      simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using
        e.symm.toMonoidHom.map_isConj hConj
    have hVal : wordMatrix (s : ℝ) x = k.val := congrArg Subtype.val (e.apply_symm_apply k)
    exact ⟨x,hX,hVal.symm ▸ hAxis⟩
  · exfalso
    apply hUnit b
    rw [← originalWordEquiv_unitBlock s b] at hConj
    change IsConj (e g) (e (markedUnitBlock b)) at hConj
    simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using
      e.symm.toMonoidHom.map_isConj hConj

private theorem originalWord_ne_one_of_noPower {g : FreeGroup Bool} (hg : NoPower g) :
    g ≠ 1 := by
  rintro rfl
  exact hg 1 2 le_rfl (one_pow _)

/-- Common marked nonperipheral primitive classes of bounded length can
always be cyclically represented from one finite catalogue of words. -/
theorem finite_compact_axis_marked_code (R T : ℝ) :
    ∃ C : Set (FreeGroup Bool), C.Finite ∧
      ∀ s : ℝ≥0, ∀ g : FreeGroup Bool, HasCompactAxis (wordMatrix (s : ℝ) g) R →
        wordLength (s : ℝ) g ≤ T → g ∈ C := by
  let K := closedBall UpperHalfPlane.I (R + T)
  let C : Set (FreeGroup Bool) := {g | ∃ w ≥ 2, ∃ z ∈ K, sourceHom w g • z ∈ K}
  refine ⟨C,normalized_pair_finite_compact_movers_at_endpoint K (isCompact_closedBall _ _),?_⟩
  intro s g hAxis hT
  obtain ⟨hHyper,z,⟨t,rfl⟩,hz⟩ := hAxis
  let A := wordMatrix (s : ℝ) g
  have hDist : dist (hyperbolicAxis A hHyper t) (A • hyperbolicAxis A hHyper t) =
      wordLength (s : ℝ) g :=
    (hyperbolicAxis_displacement A hHyper t).trans (translationLength_eq_traceLength A hHyper)
  have hNonneg : 0 ≤ T := (traceLength_pos A hHyper).le.trans hT
  have hBase : dist (hyperbolicAxis A hHyper t) UpperHalfPlane.I ≤ R := hz
  refine ⟨sourceParameter s,sourceParameter_le s,hyperbolicAxis A hHyper t,?_,?_⟩
  · exact mem_closedBall.mpr (by linarith only [hBase,hNonneg])
  · apply mem_closedBall.mpr
    change dist (A • hyperbolicAxis A hHyper t) UpperHalfPlane.I ≤ R + T
    have hTri := dist_triangle (A • hyperbolicAxis A hHyper t) (hyperbolicAxis A hHyper t)
      UpperHalfPlane.I
    rw [dist_comm (A • _) (hyperbolicAxis A hHyper t),hDist] at hTri
    linarith only [hTri,hBase,hT]

private theorem marked_trace_ge_two (s : ℝ≥0) (g : FreeGroup Bool) :
    2 ≤ |Matrix.trace (wordMatrix (s : ℝ) g).val| := by
  let : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  exact FreeLoops.abs_trace_ge_two (sourceGroup s) (originalWordEquiv s g)

theorem marked_length_continuous (g : FreeGroup Bool) :
    Continuous (fun s : ℝ≥0 => wordLength (s : ℝ) g) := by
  have h := ((wordTrace_continuous g).comp
    (continuous_subtype_val : Continuous (Subtype.val : ℝ≥0 → ℝ))).abs.div_const 2
  have hDom (s : ℝ≥0) : |Matrix.trace (wordMatrix (s : ℝ) g).val| / 2 ∈ Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ |Matrix.trace (wordMatrix (s : ℝ) g).val| / 2
    exact (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
      (by simpa only [one_mul] using marked_trace_ge_two s g)
  change Continuous (fun s : ℝ≥0 =>
    2 * Real.arcosh (|Matrix.trace (wordMatrix (s : ℝ) g).val| / 2))
  exact continuous_const.mul (Real.continuousOn_arcosh.comp_continuous h hDom)

private def lengthAttainedIn (R : ℝ) (g : FreeGroup Bool) : Set ℝ≥0 :=
  {s | ∃ z ∈ closedBall UpperHalfPlane.I R,
    dist z (wordMatrix (s : ℝ) g • z) = wordLength (s : ℝ) g}

private theorem lengthAttainedIn_closed (R : ℝ) (g : FreeGroup Bool) :
    IsClosed (lengthAttainedIn R g) := by
  let K := closedBall UpperHalfPlane.I R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let B : Set (ℝ≥0 × K) := {p | dist (p.2 : ℍ) (wordMatrix (p.1 : ℝ) g • (p.2 : ℍ)) =
    wordLength (p.1 : ℝ) g}
  have hS : Continuous (fun p : ℝ≥0 × K => wordMatrix (p.1 : ℝ) g) :=
    (wordMatrix_continuous g).comp (continuous_subtype_val.comp continuous_fst)
  have hZ : Continuous (fun p : ℝ≥0 × K => (p.2 : ℍ)) :=
    continuous_subtype_val.comp continuous_snd
  have hB : IsClosed B :=
    isClosed_eq (hZ.dist (hS.smul hZ)) ((marked_length_continuous g).comp continuous_fst)
  have hImg : (Prod.fst : ℝ≥0 × K → ℝ≥0) '' B = lengthAttainedIn R g := by
    ext s
    constructor
    · rintro ⟨⟨p,z⟩,hz,rfl⟩
      exact ⟨z.val,z.property,hz⟩
    · rintro ⟨z,hz,hEq⟩
      exact ⟨(s,⟨z,hz⟩),hEq,rfl⟩
  rw [← hImg]
  exact isClosedMap_fst_of_compactSpace _ hB

private theorem length_pos_of_attained (R : ℝ) {g : FreeGroup Bool} (hg : g ≠ 1)
    {s : ℝ≥0} (hs : s ∈ lengthAttainedIn R g) : 0 < wordLength (s : ℝ) g := by
  obtain ⟨z,_,hz⟩ := hs
  rw [← hz,dist_pos]
  intro hFix
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  have hOne : (originalWordEquiv s g : sourceGroup s) = 1 := by
    apply IsCancelSMul.right_cancel _ _ z
    rw [one_smul]
    exact hFix.symm
  exact hg ((originalWordEquiv s).injective (hOne.trans (map_one _).symm))

private theorem marked_hyperbolic_set_closed (g : FreeGroup Bool) (hg : NoPower g)
    (hUnit : ∀ b, ¬IsConj g (markedUnitBlock b)) :
    IsClosed {s : ℝ≥0 | 2 < |Matrix.trace (wordMatrix (s : ℝ) g).val|} := by
  obtain ⟨R,_,hR⟩ := exists_compactOrbitSectorRadius
  obtain ⟨C,hC,hCode⟩ := finite_compact_axis_marked_code R 1
  let D : Set (FreeGroup Bool) := {x ∈ C | IsConj g x}
  let E : Set ℝ≥0 := ⋃ x ∈ D, lengthAttainedIn R x
  have hD : D.Finite := hC.subset fun _ hx => hx.1
  have hE : IsClosed E := hD.isClosed_biUnion fun x _ => lengthAttainedIn_closed R x
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have htrace : |Matrix.trace (wordMatrix (s : ℝ) g).val| = 2 :=
    le_antisymm (le_of_not_gt hs) (marked_trace_ge_two s g)
  have h0 : wordLength (s : ℝ) g = 0 := by
    norm_num [wordLength,traceLength,htrace]
  have hNotE : s ∉ E := by
    intro he
    obtain ⟨x,hx,hAt⟩ := mem_iUnion₂.mp he
    have hpos := length_pos_of_attained R (originalWord_ne_one_of_noPower
      ((noPower_isConj hx.2).mp hg)) hAt
    rw [← wordLength_isConj (s : ℝ) hx.2,h0] at hpos
    exact (lt_irrefl 0) hpos
  have hOpen : IsOpen (Eᶜ ∩ {s : ℝ≥0 | wordLength (s : ℝ) g < 1}) :=
    hE.isOpen_compl.inter (isOpen_lt (marked_length_continuous g) continuous_const)
  have hMem : s ∈ Eᶜ ∩ {s : ℝ≥0 | wordLength (s : ℝ) g < 1} :=
    ⟨hNotE,by simp [h0]⟩
  apply Filter.mem_of_superset (hOpen.mem_nhds hMem)
  intro t ht hHyper
  obtain ⟨x,hX,hAx⟩ := marked_hyperbolic_compact_conjugate hR t g hg hUnit hHyper
  have hLen : wordLength (t : ℝ) x ≤ 1 := (wordLength_isConj _ hX).symm.trans_le (le_of_lt ht.2)
  have hAt : t ∈ lengthAttainedIn R x := by
    obtain ⟨hHyp,z,⟨u,rfl⟩,hBall⟩ := hAx
    refine ⟨_,hBall,(hyperbolicAxis_displacement _ hHyp u).trans ?_⟩
    exact translationLength_eq_traceLength _ hHyp
  exact ht.1 (mem_iUnion₂.mpr ⟨x,⟨hCode t x hAx hLen,hX⟩,hAt⟩)

/-- All original primitive marked words other than the pinching word and
its inverse retain their conjugacy-class type at the literal endpoint. -/
theorem marked_hyperbolic_iff_zero (g : FreeGroup Bool) (hg : NoPower g)
    (hUnit : ∀ b, ¬IsConj g (markedUnitBlock b)) (s : ℝ≥0) :
    2 < |Matrix.trace (wordMatrix (s : ℝ) g).val| ↔ 2 < |Matrix.trace (wordMatrix 0 g).val| := by
  let : PreconnectedSpace ℝ≥0 := Subtype.preconnectedSpace (isPreconnected_Ici (a := (0 : ℝ)))
  let U : Set ℝ≥0 := {s | 2 < |Matrix.trace (wordMatrix (s : ℝ) g).val|}
  have hOp : IsOpen U :=
    isOpen_lt continuous_const (((wordTrace_continuous g).comp continuous_subtype_val).abs)
  have hCl : IsClopen U := ⟨marked_hyperbolic_set_closed g hg hUnit,hOp⟩
  change s ∈ U ↔ (0 : ℝ≥0) ∈ U
  rcases isClopen_iff.mp hCl with h | h <;> rw [h] <;> simp

end WP.V5.Spectral.SchulzeExact
