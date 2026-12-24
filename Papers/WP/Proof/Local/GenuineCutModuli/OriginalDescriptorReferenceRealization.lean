import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowPullback
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPMarkedWindowOriginalChildren
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Every stable connected genuine labelled cut descriptor of the right
original Euler type has an actual original simple reference realization. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1100000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance descriptorRealizationDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance descriptorRealizationFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

include hg in
private theorem original_descriptor_components_pos_of_stable (D : MulticurveCutData n r)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) : 0 < D.components := by
  by_contra hn
  have hZero : D.components = 0 := Nat.eq_zero_of_not_pos hn
  have ht (c : Fin D.components) : False := by
    have hc := c.isLt
    omega
  have hn₀ : n = 0 := by
    by_contra n0
    exact ht (D.cuspVertex ⟨0,Nat.pos_of_ne_zero n0⟩)
  have hr₀ : r = 0 := by
    by_contra r0
    exact ht (D.edgeVertex (⟨0,Nat.pos_of_ne_zero r0⟩,0))
  have hSum : (∑ c : Fin D.components, D.genus c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    exact (ht c).elim
  have hg₁ : g = 1 := by omega
  have hFalse : Stable 1 0 := by simpa only [hg₁,hn₀] using hg
  exact (show ¬ Stable 1 0 by decide) hFalse

include Slices in
/-- The original reference surface contains a genuine simple ordered cut
with exactly the prescribed labelled stable connected descriptor. -/
theorem exists_original_reference_cut_of_stable_descriptor
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    ∃ (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a),
      let η := prescribedNativeTuple R l a
      let hη := prescribedNativeTuple_simple_disjoint R l a ha
      Nonempty ((cutData l.group η hη.1 hη.2.1 hη.2.2 (actual_reference_native_finite_area (S).reference l)
        (peripheralCuspClassEquiv R l P)).Isomorphism D) := by
  let root : Fin D.components := ⟨0,original_descriptor_components_pos_of_stable hg D hEuler⟩
  let x : PositiveLengths r := ⟨fun _ => 1,fun _ => zero_lt_one⟩
  let Y : PieceTuple (G := G) D x.val := fun c => by
    let C := Slices.typeSource (D.genus c) (D.boundaryCount c) (st c)
    let L' := cutLengthFace D x c
    let F := C.family.coordinates L'.val L'.nonnegative
    let z : PositiveFNDomain (D.genus c) (D.boundaryCount c) := ⟨(fun _ => 1, fun _ => 0),fun _ => zero_lt_one⟩
    let p := F.chart.symm z
    let q := Classical.choose (Quot.exists_rep p)
    exact C.toOriginal L'.val L'.nonnegative (BorderedWP.toModuli q)
  obtain ⟨_,p,hD,_,_,_⟩ := exists_original_wp_window_with_prescribed_marked_walls_of_original_children
    A hc W₀ Slices D st hg β hLabels hConn hEuler root x (fun _ => 0) 1 (fun _ => le_rfl) Y
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep ((S).moduli.symm p.1)
  have hX : (S).moduli (toUnmarkedClass ρ) = p.1 :=
    (congrArg (S).moduli hρ).trans ((S).moduli.apply_symm_apply p.1)
  let E (X : G.Moduli g n (fun _ => 0)) := ∃ ω : Window (A.model g n X) r 1,
    Nonempty ((descriptor (A.model g n X) (hc g n X) (L X) (β X) ω).Isomorphism D)
  have hE : E p.1 := ⟨p.2.val,⟨hD⟩⟩
  obtain ⟨ω,⟨hDesc⟩⟩ := Eq.mp (congrArg E hX.symm) hE
  obtain ⟨a,ha,_,_,_,⟨hIso⟩⟩ := exists_original_ambient_window_reference_pullback A hc W₀ hg β hLabels ρ l ω
  exact ⟨a,ha,⟨hIso.trans hDesc⟩⟩

end WP.V5.GenuineChildCut
