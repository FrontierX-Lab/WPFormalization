import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap

/-! The nonvanishing locus of an actual nonzero line section on a
proper integral curve has a genuine finite reduced complementary
closed scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] specializationOrder

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

private abbrev V := actualZariskiLinePowerSections_nonvanishing O u s

/-- The literal complement of the original nonvanishing open. -/
def actualZariskiLinePowerSections_zeroSupport : Closeds X :=
  ⟨(V O u s : Set X)ᶜ, (V O u s).isOpen.isClosed_compl⟩

/-- The actual reduced closed scheme of zeros of the original section. -/
abbrev actualZariskiLinePowerSections_reducedZeroScheme : Scheme.{0} :=
  (vanishingIdeal (actualZariskiLinePowerSections_zeroSupport O u s)).subscheme

/-- The closed immersion of the actual reduced zero scheme into the
same original curve that carries the section. -/
abbrev actualZariskiLinePowerSections_reducedZeroSchemeι :
    actualZariskiLinePowerSections_reducedZeroScheme O u s ⟶ X :=
  (vanishingIdeal (actualZariskiLinePowerSections_zeroSupport O u s)).subschemeι

/-- This actual closed zero scheme has the reduced structure. -/
theorem actualZariskiLinePowerSections_reducedZeroScheme_isReduced :
    IsReduced (actualZariskiLinePowerSections_reducedZeroScheme O u s) :=
  vanishingIdeal_subscheme_isReduced _

/-- Its actual image is the literal complement of the nonvanishing open. -/
theorem actualZariskiLinePowerSections_reducedZeroSchemeι_range :
    Set.range (actualZariskiLinePowerSections_reducedZeroSchemeι O u s) =
      (V O u s : Set X)ᶜ := by
  change Set.range
    (vanishingIdeal (actualZariskiLinePowerSections_zeroSupport O u s)).subschemeι = _
  rw [range_subschemeι]
  rfl

set_option maxHeartbeats 1400000 in
-- The exact chart coordinates of a nonzero section cannot all be nilpotent on a reduced scheme.
/-- A nonzero section on a reduced scheme has a nonempty original
nonvanishing open when its chosen frames are in compact opens. -/
theorem actualZariskiLinePowerSections_nonvanishing_nonempty_of_nonzero [IsReduced X]
    (hCover : ∀ i, IsCompact (O i : Set X)) (hs : s ≠ 0) :
    (V O u s : Set X).Nonempty := by
  by_contra! hV
  have hBot : V O u s = ⊥ := Opens.ext hV
  apply hs
  apply Subtype.ext
  funext i
  have hChart : actualZariskiLinePowerSections_chartOpen O u s i = ⊥ := by
    apply bot_unique
    have hle := le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i
    change _ ≤ V O u s at hle
    rwa [hBot] at hle
  have hCompact : IsCompact (((⊤ : X.Opens) ⊓ O i : X.Opens) : Set X) := by
    simpa only [top_inf_eq] using hCover i
  change X.basicOpen (s.val i) = ⊥ at hChart
  have hNil : IsNilpotent (s.val i) :=
    (X.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hCompact _).mpr hChart
  exact isNilpotent_iff_eq_zero.mp hNil

private theorem integralCurve_closedComplementOfNonemptyOpen_finite [IrreducibleSpace ↥X]
    [NoetherianSpace ↥X] (hDim : topologicalKrullDim X ≤ 1) {W : X.Opens}
    (hW : (W : Set X).Nonempty) : ((W : Set X)ᶜ).Finite := by
  let C : Set X := (W : Set X)ᶜ
  have hC : IsClosed C := W.isOpen.isClosed_compl
  have hProper : C ≠ Set.univ := by
    intro h
    obtain ⟨x, hx⟩ := hW
    have hx' : x ∈ C := by rw [h]; trivial
    exact hx' hx
  let _ : QuasiSober C := (Topology.IsClosedEmbedding.subtypeVal hC).quasiSober
  have hf := NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (show closure C ≠ Set.univ by rwa [hC.closure_eq])
  refine hf.subset fun x hx ↦ ⟨hx, ?_⟩
  have hGeneric : x ≠ genericPoint ↥X := by
    rintro rfl
    apply hProper
    exact Set.eq_univ_of_univ_subset (by
      rw [← genericPoint_closure ↥X]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) hC)
  have hCo (y : X) : coheight y ≤ 1 := by
    have h := coheight_le_krullDim y
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥X))] at h
    exact WithBot.coe_le_coe.mp (h.trans hDim)
  have hlt : x < genericPoint ↥X := lt_of_le_of_ne (genericPoint_specializes x) hGeneric
  have hPos := coheight_strictAnti hlt ((hCo _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact le_antisymm (hCo x) (Order.one_le_iff_ne_zero.mpr (ne_of_gt (zero_le.trans_lt hPos)))

/-- The original reduced zero scheme of a nonzero section of a line
on a proper integral curve of dimension one has finitely many points. -/
theorem actualZariskiLinePowerSections_reducedZeroScheme_finite
    {K : Type} [Field K] [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X ≤ 1)
    (hs : s ≠ 0) : Finite ↥(actualZariskiLinePowerSections_reducedZeroScheme O u s) := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  have hV := actualZariskiLinePowerSections_nonvanishing_nonempty_of_nonzero O u s
    (fun i ↦ NoetherianSpace.isCompact _) hs
  have hF := integralCurve_closedComplementOfNonemptyOpen_finite hDim hV
  let δ := actualZariskiLinePowerSections_reducedZeroSchemeι O u s
  have hR : Set.range δ = (V O u s : Set X)ᶜ :=
    actualZariskiLinePowerSections_reducedZeroSchemeι_range O u s
  let _ : Finite (Set.range δ) := hR.symm ▸ hF
  apply Finite.of_injective (Set.rangeFactorization δ)
  intro x y h
  exact δ.isClosedEmbedding.injective (congrArg (fun z : Set.range δ ↦ z.val) h)

end WP.AlgebraicGeometry.MarkedCurves
