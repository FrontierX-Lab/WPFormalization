import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildPantsDescriptors
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorReferenceRealization
import Papers.WP.Proof.Local.GenuineCutModuli.CutFNDimensions
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The reference surface contains an actual pants decomposition adapted
to the prescribed original cut and the original child pants diagrams. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 3000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

private theorem restrict_simple_reference_cut {Γ : SurfaceGroup} {u r : ℕ}
    (a : Fin u → PSLAxis Γ) (ha : IsSimpleCut Γ a) (i : Fin r ↪ Fin u) :
    IsSimpleCut Γ (a ∘ i) :=
  ⟨fun j => ha.1 (i j),fun j k hk => ha.2 (i j) (i k) (i.injective.ne hk)⟩

private theorem actual_reference_pants_after_index_congr
    (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {g n m : ℕ} (P : PeripheralSystem R.val n) (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (hDim : m = pantsDimension g n) (stock : ReferencePants R P g)
    (a : Fin m → PSLAxis R.val) (ha : IsSimpleCut R.val a)
    (hPants :
      let κ := prescribedNativeTuple R.val l a
      let h := prescribedNativeTuple_simple_disjoint R.val l a ha
      let D := cutData l.group κ h.1 h.2.1 h.2.2 hf (peripheralCuspClassEquiv R.val l P)
      ∀ v, D.genus v = 0 ∧ D.boundaryCount v = 3) :
    ∃ P' : ReferencePants R P g, ∀ i, P'.axis (finCongr hDim i) = a i := by
  subst m
  obtain ⟨P',h⟩ := exists_original_reference_pants_of_trivalent_cut R l P hf a ha stock hPants
  exact ⟨P',fun i => congrFun h i⟩

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)
  (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "kid" => fun c : Fin D.components => pantsDimension (D.genus c) (D.boundaryCount c)
local notation "T" => originalChildPantsDescriptor W₀ D st
local notation "C" => D.refineByChildren (T)
local notation "m" => r + Fintype.card (D.ChildEdges (k := kid))
local notation "ι" => D.refineKeepEdges (k := kid)
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface

include J in
/-- The actual original complete reference has an adapted pants cut. Its
first designated edges give the prescribed original cut, and the remaining
cut in each vertex is exactly its fixed original child pants diagram. -/
theorem exists_original_adapted_reference_pants
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    ∃ (a : Fin (m) → PSLAxis R) (ha : IsSimpleCut R a) (b : ReferencePants (S).reference P g)
      (hDim : (m) = pantsDimension g n),
      (∀ i, b.axis (finCongr hDim i) = a i) ∧
      let κ := prescribedNativeTuple R l a
      let hκ := prescribedNativeTuple_simple_disjoint R l a ha
      let hf := actual_reference_native_finite_area (S).reference l
      let P₀ := peripheralCuspClassEquiv R l P
      let F := cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀
      let E := cutData l.group (κ ∘ ι) (hκ.1.comp (ι).injective) (fun j => hκ.2.1 (ι j))
        (fun j k hj => hκ.2.2 (ι j) (ι k) ((ι).injective.ne hj)) hf P₀
      Nonempty (F.Isomorphism (C)) ∧ Nonempty (E.Isomorphism D) := by
  have hT (c : Fin D.components) := original_child_pants_descriptor_properties W₀ D st c
  have hConnected := D.refineByChildren_connected (T) hConn (fun c => (hT c).1)
  have hZero (c : Fin D.components) (v : Fin ((T) c).components) : ((T) c).genus v = 0 :=
    ((hT c).2.1 v).1
  have hLocal (c : Fin D.components) : (kid) c + 1 = D.genus c + ((T) c).components :=
    (hT c).2.2
  have hFineEuler := D.refineByChildren_pants_euler (T) hEuler hLocal hZero
  have hFine (c : Fin (C).components) : (C).genus c = 0 ∧ (C).boundaryCount c = 3 :=
    D.refineByChildren_pants (T) (fun v => (hT v).2.1) c
  have hSt (c : Fin (C).components) : Stable ((C).genus c) ((C).boundaryCount c) := by
    rw [(hFine c).1,(hFine c).2]
    decide
  obtain ⟨a,ha,⟨M⟩⟩ := exists_original_reference_cut_of_stable_descriptor (r := m) A hc W₀ J hg β hLabels l (C) hSt hConnected hFineEuler
  let κ := prescribedNativeTuple R l a
  let hκ := prescribedNativeTuple_simple_disjoint R l a ha
  let hf := actual_reference_native_finite_area (S).reference l
  let P₀ := peripheralCuspClassEquiv R l P
  have hh (v : Fin (cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).components) :
      (cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).genus v = 0 ∧
        (cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).boundaryCount v = 3 :=
    ⟨(M.genus_eq v).symm.trans (hFine (M.vertexEquiv v)).1,
      (M.boundaryCount_eq v).trans (hFine (M.vertexEquiv v)).2⟩
  have hDim : (m) = pantsDimension g n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (pantsDimension_cut_add D hg st hEuler).symm
  obtain ⟨b,hb⟩ := actual_reference_pants_after_index_congr (S).reference l P hf hDim (S).pants a ha hh
  have hChildEuler (c : Fin D.components) :
      (∑ v : Fin ((T) c).components, ((T) c).genus v) + (kid) c + 1 = D.genus c + ((T) c).components := by
    simp only [hZero,Finset.sum_const_zero,zero_add]
    exact hLocal c
  let K := D.refineByChildren_gluing (T) (fun c => (hT c).1) hChildEuler
  let Q := nativeOrderedCutGluing l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀ (ι)
  exact ⟨a,ha,b,hDim,hb,⟨M⟩,Q.coarse_isomorphism (K.relabelFine M)⟩

end WP.V5.GenuineChildCut
