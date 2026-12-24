import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceFibre

/-! Pointwise sums of original geometric windows over their exact
cutoff orbit of ordered reference words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 320000

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance windowLengthSumDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L[X]).group :=
  source_lift_discrete (A.model g n X).surface (L[X])
local instance windowLengthSumFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L[X]).group ℍ :=
  source_lift_free (A.model g n X).surface (L[X])

local notation "D₀[" l "," a "," ha "]" =>
  cutData (l).group (prescribedNativeTuple R l a)
    (prescribedNativeTuple_simple_disjoint R l a ha).1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.2
    (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)

/-- The original finite-cut length sum preserves each term under the
actual fixed-marking window bijection. -/
theorem trueShapeLengthSum_eq_reference_orbit_lengths
    (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[Y]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (hX : (S).moduli (toUnmarkedClass ρ) = X)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) :
    trueShapeLengthSum A hc (g := g) (n := n) β (D₀[l,a,ha]) W F X =
      ∑' w : {w : MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck) //
          ∀ i : Fin r, originalMarkedWordLength ρ (w.val i) ≤ W},
        F (fun i => originalMarkedWordLength ρ (w.val.val i)) := by
  classical
  let B := A.model g n X
  let C : Set (Window B r W) := {ω | Nonempty ((descriptor B (hc g n X) (L[X]) (β X) ω).Isomorphism (D₀[l,a,ha]))}
  let f (ω : Window B r W) := F (fun i => B.curves.length (ω.val i))
  obtain ⟨_,E,_,hLen⟩ := exists_original_ambient_window_reference_fibre_equiv A hc W₀ hg X l a ha β hLabels ρ hX W
  calc
    _ = ∑' ω : C, f ω.val := by
      rw [tsum_subtype C f]
      rfl
    _ = _ := by
      rw [← E.tsum_eq (fun w => F (fun i => originalMarkedWordLength ρ (w.val.val i)))]
      exact tsum_congr (fun ω => congrArg F (funext (hLen ω)).symm)

end WP.V5.GenuineChildCut
