import Papers.WP.Proof.Local.GenuineCutModuli.DisintegrationTarget
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedEmptyCutMarking
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

/-! An empty ordered cut has one ambient component, one ordered window,
and a unit physical edge-length measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Pointwise

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CosetUnfolding
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- The numbered empty cut retains all original cusp labels at its sole
ambient vertex. -/
def emptyCutDescriptor (g n : ℕ) : MulticurveCutData n 0 where
  components := 1
  genus := fun _ => g
  cuspVertex := fun _ => 0
  edgeVertex := fun i => i.1.elim0

/-- Connectivity and the unchanged Euler relation determine the original
rank-zero descriptor exactly. -/
theorem eq_emptyCutDescriptor {g n : ℕ} (D : MulticurveCutData n 0)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + 0 + 1 = g + D.components) :
    D = emptyCutDescriptor g n := by
  have hSub : Subsingleton (Fin D.components) := by
    refine ⟨fun c d => ?_⟩
    have h := hConn.2 c (Finset.mem_univ c) d (Finset.mem_univ d)
    induction h with
    | refl => rfl
    | tail _ hStep _ =>
      obtain ⟨_,_,i,_⟩ := hStep
      exact i.elim0
  obtain ⟨v,_⟩ := hConn.1
  let _ : Unique (Fin D.components) := ⟨⟨v⟩,fun _ => Subsingleton.elim _ _⟩
  have hCard : Fintype.card (Fin D.components) = 1 := Fintype.card_unique
  have hN : D.components = 1 := by
    simpa only [Fintype.card_fin] using hCard
  cases D with
  | mk components genus cuspVertex edgeVertex =>
    change components = 1 at hN
    subst components
    have hG : genus 0 = g := by
      change (∑ c : Fin 1, genus c) + 0 + 1 = g + 1 at hEuler
      simpa only [Fin.sum_univ_one,add_zero,Nat.add_right_cancel_iff] using hEuler
    have hGenus : genus = fun _ => g := funext fun c =>
      ((congrArg genus (Subsingleton.elim c (0 : Fin 1)))).trans hG
    have hCusps : cuspVertex = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    have hEdges : edgeVertex = fun j : Fin 0 × Fin 2 => j.1.elim0 :=
      funext fun j => j.1.elim0
    simp only [emptyCutDescriptor,hGenus,hCusps,hEdges]

/-- There is no orientation-index factor from the empty set of edges. -/
theorem orientationStabilizerIndex_rank_zero {n : ℕ} (D : MulticurveCutData n 0) :
    D.orientationStabilizerIndex = 1 := by
  let b : Fin 0 → Bool := fun _ => false
  have hb : D.FlipPreserves b := ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun i => i.elim0⟩
  let _ : Unique {c : Fin 0 → Bool // D.FlipPreserves c} :=
    ⟨⟨⟨b,hb⟩⟩,fun c => Subtype.ext (funext fun i => i.elim0)⟩
  exact Nat.card_unique

/-- The unique ordered window exists at every original cutoff. -/
def emptyOriginalWindow (B : BorderedGeometry) (W : ℝ) : Window B 0 W :=
  ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

/-- The literal original native cut of an empty window has no removed wall. -/
theorem orderedCut_rank_zero {Δ : Subgroup SL(2, ℝ)} [IsCancelSMul Δ ℍ]
    (κ : Fin 0 → Classes.Primitive Δ) : MarkedCut.orderedCut Δ κ = ∅ := by
  classical
  ext a
  constructor
  · rintro h
    exact (Finset.mem_image.mp h).choose.elim0
  · intro ha
    exact (Finset.notMem_empty a ha).elim

/-- The effective group of the original empty chamber is the full original
ambient deck subgroup. -/
theorem cutStabilizer_empty_eq_top (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z : ℍ) :
    cutStabilizer Γ l ∅ z = ⊤ := by
  ext d
  obtain ⟨b,rfl⟩ := l.equivalence.surjective d
  rw [cutStabilizer_mem]
  change b • cutComponent l.group ∅ z = cutComponent l.group ∅ z ↔ _
  rw [cutComponent_empty]
  simp

/-- The rank-zero length coordinate consists of the single empty vector. -/
def emptyPhysicalLengths : PositiveLengths 0 := ⟨fun _ => 0,fun i => i.elim0⟩

/-- Lebesgue measure in the empty physical edge product has mass one. -/
theorem positiveLengthMeasure_rank_zero :
    positiveLengthMeasure (r := 0) = Measure.dirac emptyPhysicalLengths := by
  let U : Set (Fin 0 → ℝ) := {x | ∀ i, 0 < x i}
  have hU : U = univ := by ext x; simp [U]
  have hMeas : MeasurableSet U := by rw [hU]; exact MeasurableSet.univ
  have hPush : (positiveLengthMeasure (r := 0)).map Subtype.val = volume := by
    unfold positiveLengthMeasure
    change ((volume : Measure (Fin 0 → ℝ)).comap Subtype.val).map Subtype.val = _
    exact (map_comap_subtype_coe hMeas volume).trans (by rw [hU,Measure.restrict_univ])
  have hVol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
    simp
  have hTotal : positiveLengthMeasure (r := 0) univ = 1 := by
    rw [←hPush,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at hVol
    exact hVol
  have hOne (x : PositiveLengths 0) : x = emptyPhysicalLengths :=
    Subtype.ext (funext fun i => i.elim0)
  ext s hs
  by_cases h : emptyPhysicalLengths ∈ s
  · have hS : s = univ := eq_univ_iff_forall.mpr fun x => (hOne x).symm ▸ h
    rw [hS,Measure.dirac_apply' _ MeasurableSet.univ]
    simpa using hTotal
  · have hS : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => h (hOne x ▸ hx)
    simp [hS]

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {g n : ℕ} (D : MulticurveCutData n 0) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- The original rank-zero factory finds the one ambient genus component
with all the existing labelled cusps. -/
theorem empty_original_descriptor_eq (X : G.Moduli g n (fun _ => 0)) :
    descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface)
      (β X) (emptyOriginalWindow (A.model g n X) W) = emptyCutDescriptor g n := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let w := emptyOriginalWindow B W
  let κ := nativeTuple B (hc g n X) l w
  let hi := nativeTuple_injective B (hc g n X) l w
  let hs := nativeTuple_simple B (hc g n X) l w
  let hd := nativeTuple_disjoint B (hc g n X) l w
  apply eq_emptyCutDescriptor
  · exact descriptor_connected B (hc g n X) l (β X) w
  · have hEuler := WP.V5.Stage1.OriginalMarkedCut.cut_euler B (hc g n X) l κ hi hs hd (β X)
      (A.topology g n X).2 (A.cusped g n X)
    rw [(A.topology g n X).1] at hEuler
    exact hEuler

/-- The unique ordered empty window, with its actual factory descriptor. -/
def emptyOriginalActualPoint (hD : D = emptyCutDescriptor g n)
    (X : G.Moduli g n (fun _ => 0)) : ActualPoint A hc β D W :=
  ⟨X,emptyOriginalWindow (A.model g n X) W,by
    rw [empty_original_descriptor_eq A hc W β X,hD]
    exact ⟨MulticurveCutData.Isomorphism.refl _⟩⟩

variable {B : SourceBundle A hc} (W₀ : ClassicalWPSource B) (J : ClassicalBorderedSlices W₀)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The exact geometric sum at rank zero has precisely the original empty
window's decoded value, with no finite relabelling multiplicity. -/
theorem trueShapeSum_rank_zero_eq_empty_original_point
    (hD : D = emptyCutDescriptor g n)
    (F : ∀ p : ActualPoint A hc β D W,
      PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (ψ : CutModuli (W0 := W₀) (D := D) J st → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) :
    trueShapeSum A hc β D W W₀ J st F ψ X =
      ψ (decode A hc β D W W₀ J st F (emptyOriginalActualPoint A hc D W β hD X)) := by
  classical
  let p := emptyOriginalActualPoint A hc D W β hD X
  rw [trueShapeSum,tsum_eq_single (emptyOriginalWindow (A.model g n X) W)]
  · have hW : Nonempty ((descriptor (A.model g n X) (hc g n X)
        (chosenSourceLift (A.model g n X).surface) (β X)
        (emptyOriginalWindow (A.model g n X) W)).Isomorphism D) := p.2.property
    exact dite_eq_left hW
  · intro w hw
    exact (hw (Subtype.ext (funext fun i => i.elim0))).elim

end WP.V5.GenuineChildCut
