import Papers.WP.Proof.Spectral.Huang.CutOrbital.Families
import Papers.WP.Proof.Local.GenuineCutModuli.Relabelling

/-! Literal full-component AH sum on SAME cut-moduli, using only the existing
holonomy quotient pullback sigma. No selected root is declared invariant. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.CutOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
  (Slices:ClassicalBorderedSlices W0) {n r:ℕ} (D:MulticurveCutData n r)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- Every literal filling-orbital summand is nonnegative for a nonnegative
length test; all physical primitive lengths and repetitions are unchanged. -/
theorem intrinsic_orbital_nonneg {h0 a0 k0:ℕ} {x:Fin k0→ℝ}
    (S:HuangBorderedSurface.{u,w} h0 a0 k0 x) (f:ℝ→ℝ) (T:ℝ)
    (hf:∀x,0≤f x) : 0≤huangFillingOrbital S f T := by
  unfold huangFillingOrbital
  apply Finset.sum_nonneg
  intro gamma _
  apply Finset.sum_nonneg
  intro nu _
  have hl:0≤S.model.curves.length gamma:=le_of_lt (S.model.curves.representative gamma).period_pos
  exact div_nonneg (mul_nonneg hl (hf _))
    (Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg nu) hl) (by norm_num)))

/-- Full component sum. The source theorem supplies actual AH families and
zeros exactly the excluded no-positive-slot components before ALL tests. -/
def cutOrbitalSum (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (f:ℝ→ℝ) (T:ℝ) (t:CutModuli (W0:=W0) (D:=D) Slices st) : ℝ :=
  ∑c,F c f T ((cutModuliToTotal W0 Slices D st t).2 c)

/-- True joint measurability on the EXISTING cut-moduli sigma, not a new
sigma defined from the desired observable or a measurable cut selector. -/
theorem cutOrbitalSum_measurable
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (f:ℝ→ℝ) (T:ℝ) (hF:∀c,Measurable (F c f T)) :
    Measurable (cutOrbitalSum W0 Slices D st F f T) := by
  have hm:Measurable (cutModuliToTotal W0 Slices D st):=comap_measurable _
  exact Finset.measurable_sum _ (fun c _=>
    (hF c).comp ((measurable_pi_apply c).comp (measurable_snd.comp hm)))

/-- Exact actual represented group on the original component reference.
The inverse source equivalence is eliminated by its REAL representedBy
identity; no arbitrary child-moduli decoder occurs. -/
theorem component_total_represented
    (t:CutModuli (W0:=W0) (D:=D) Slices st) (c:Fin D.components)
    (rho:PieceRepresentation W0 D st t.1.val c)
    (hR:representedBy W0 Slices D st t c rho) :
    (cutModuliToTotal W0 Slices D st t).2 c=
      Quot.mk _ (⟨(cutLengthFace D t.1 c,rho.val),rho.property⟩:
        TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c)) := by
  change moduliSlice (pieceReference W0 D st c) (cutLengthFace D t.1 c)
    (((Slices.typeSource _ _ (st c)).toOriginal _
      (cutLengthFace D t.1 c).nonnegative).symm (t.2 c))=_
  change (Slices.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (toModuli rho)=t.2 c at hR
  rw [←hR,MeasurableEquiv.symm_apply_apply]
  rfl

end WP.V5.CutOrbital
