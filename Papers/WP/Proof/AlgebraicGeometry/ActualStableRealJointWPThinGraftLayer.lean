import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftMass

/-! Read the unweighted child event on any actual one-neck FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

variable {S : Fixed} {i j : Fin S.n} {w : S.Words} {R : ℝ}
variable (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w) (hR : R ≤ ShortExit.bound)

open MulAction

local notation "H" => stabilizer S.G w


variable (A : Adapted S LengthView.one w Prod.snd)

def kernel (w : S.Words) (R : ℝ) (D : Tests S) (y : S.X) :=
  gate w R D y * (word_subgroup_weight w).choose y

theorem measurable_kernel (w : S.Words) (R : ℝ) {D : Tests S} (hD : MeasurableSet D) :
    Measurable (kernel w R D) :=
  (measurable_gate w R hD).mul (word_subgroup_weight w).choose_spec.1

def layer (R : ℝ) (D : Tests S) (t : ℝ) :=
  ∫⁻ z, kernel w R D (A.glue (t,z)) ∂rawMeasure A.D

include hi hj h hR in
theorem layer_integral {T : Fixed} (e : T.Words → S.Words)
    (B : Tests T) (hB : MeasurableSet B) :
    S.ν (event (graft w R e B)) = ∫⁻ t, layer A R (graft w R e B) t ∂Leading.ray := by
  let _ := rawSigma A.D
  rw [unfold_graft hi hj h hR e B hB]
  have hk := measurable_kernel w R (measurable_graft w R e hB)
  change (∫⁻ y, kernel w R (graft w R e B) y ∂S.μ) = _
  rw [← A.glue_preserving.lintegral_comp hk]
  exact lintegral_prod _ (hk.comp A.glue_preserving.measurable).aemeasurable

variable {Z : Fin 1 → Fixed} (e : (Z 0).Words → S.Words) (B : Tests (Z 0))
    (t : ℝ) (G : Offsets S) (D : Parts A.D Z)
local notation "x" => LengthView.one.put t

include hi hj h hR in
theorem layer_eq (hB : Invariant B) (hm : MeasurableSet B)
    (K : (G.changed A).Sewing (x) D)
    (he : ∀ u v, lengths ((G.changed A).sewn (x) D u) (e v) = lengths (u.2 0) v) :
    layer A R (graft w R e B) t =
      (Ioo 0 R).indicator (fun s => (Z 0).ν (event B) * ENNReal.ofReal s) ((x).val 0) := by
  let f := G.inverse.onSlice A (x) ∘ D.parameters
  have hf : MeasurePreserving f (input Z 1) (rawMeasure A.D) :=
    (G.inverse.slice_preserving A (x)).comp D.parameters_preserving
  have hp : Measurable (fun c => A.glue (t,c)) :=
    A.glue_preserving.measurable.comp measurable_prodMk_left
  have hk := measurable_kernel w R (measurable_graft w R e hm)
  rw [layer,← hf.lintegral_comp (show Measurable
    (fun z => kernel w R (graft w R e B) (A.glue (t,z))) from hk.comp hp)]
  have hz : (G.changed A).sewn (x) D = fun u => A.glue (t,f u) :=
    funext (A.glue_slice G D t)
  simp_rw [← congrFun hz]
  refine slice_mass hi hj h hR e B K.cutting he hB hm ?_ ?_
  · rw [hz]
    exact hp.comp hf.measurable
  intro u
  unfold lengths
  rw [← (G.changed A).words,(G.changed A).read_sewn]
  rfl

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
