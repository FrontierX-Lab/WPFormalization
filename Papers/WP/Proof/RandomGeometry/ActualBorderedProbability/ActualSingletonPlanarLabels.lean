import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumes
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The literal one-waist cut determines a unique labelled planar side
in positive genus. Its actual stable boundary count gives at least two
cusps on the indicated side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Finset
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.RandomGeometry.OneEdgeCut

open WP.External WP.Critical

/-- The planar side of a connected one-edge cut is exactly one genus-zero
component of a separating cut. -/
theorem planarSide_iff_genus_zero_vertex {n : ℕ} (C : MulticurveCutData n 1)
    (hConn : C.ConnectedWithin Finset.univ) (S : Finset (Fin n)) :
    C.PlanarSide 0 S ↔ C.components = 2 ∧
      ∃ v, C.genus v = 0 ∧ C.cuspSet {v} = S := by
  classical
  constructor
  · rintro ⟨U,hU,hGen,hLabels⟩
    have hLe := components_le_two C hConn
    have hPos := Finset.card_pos.mpr hU.1
    have hOut := Finset.card_pos.mpr hU.2.1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,
      Fintype.card_fin] at hOut
    have hTwo : C.components = 2 := by omega
    have hOne : U.card = 1 := by omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hOne
    have hZero : C.genus v = 0 := by
      simp only [MulticurveCutData.SideGenus,Finset.sum_singleton,
        singleton_internal_empty C hConn hTwo v,Finset.card_empty,Finset.card_singleton] at hGen
      omega
    exact ⟨hTwo,v,hZero,hLabels⟩
  · rintro ⟨hTwo,v,hv,rfl⟩
    exact genus_zero_planarSide C hConn hTwo v hv

/-- A positive-genus original one-waist cut can have at most one planar
side. Its cusp labels are consequently determined without an orientation. -/
theorem planarSide_labels_unique_of_positive_genus {n g : ℕ} (C : MulticurveCutData n 1)
    (hConn : C.ConnectedWithin Finset.univ) (hg : 0 < g)
    (hEuler : (∑ v, C.genus v) + 1 + 1 = g + C.components)
    (S T : Finset (Fin n)) (hS : C.PlanarSide 0 S) (hT : C.PlanarSide 0 T) : S = T := by
  obtain ⟨hTwo,v,hv,rfl⟩ := (planarSide_iff_genus_zero_vertex C hConn S).mp hS
  obtain ⟨_,w,hw,rfl⟩ := (planarSide_iff_genus_zero_vertex C hConn T).mp hT
  have hSum := endpoint_genus_sum C hConn hTwo hEuler
  congr 2
  rcases vertex_endpoints C hConn v with hv₀ | hv₁ <;>
    rcases vertex_endpoints C hConn w with hw₀ | hw₁
  · exact hv₀.trans hw₀.symm
  · rw [hv₀] at hv
    rw [hw₁] at hw
    omega
  · rw [hv₁] at hv
    rw [hw₀] at hw
    omega
  · exact hv₁.trans hw₁.symm

/-- The inherited cusps on a stable planar side of one actual waist
number at least two. -/
theorem planarSide_labels_card {n : ℕ} (C : MulticurveCutData n 1)
    (hConn : C.ConnectedWithin Finset.univ)
    (hStable : ∀ v, WP.Stable (C.genus v) (C.boundaryCount v))
    (S : Finset (Fin n)) (hS : C.PlanarSide 0 S) : 2 ≤ S.card := by
  obtain ⟨hTwo,v,hv,rfl⟩ := (planarSide_iff_genus_zero_vertex C hConn S).mp hS
  have hDegree : CutGraphData.degree C v = 1 := by
    obtain ⟨j,rfl⟩ := (endpointEquiv C hConn hTwo).surjective v
    exact endpoint_degree C hConn hTwo j
  have h := hStable v
  unfold WP.Stable at h
  have hCard : CutGraphData.cuspCount C v = (C.cuspSet {v}).card := by
    simp only [CutGraphData.cuspCount,MulticurveCutData.cuspSet,Finset.mem_singleton,
      Fintype.card_subtype]
  rw [CutGraphData.boundaryCount_eq,hv,hDegree,hCard] at h
  omega

end WP.RandomGeometry.OneEdgeCut

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.RandomGeometry

variable {R : CofiniteSurfaceGroup} {g n : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The singleton descriptor keeps the actual primitive waist on its
own physical group, with the original labelled cusp enumeration. -/
def originalSingletonCutData (a : PSLAxis R.val) (hs : IsSimpleCut R.val (fun _ : Fin 1 => a)) :
    MulticurveCutData n 1 :=
  let κ := prescribedNativeTuple R.val l (fun _ : Fin 1 => a)
  let h := prescribedNativeTuple_simple_disjoint R.val l (fun _ : Fin 1 => a) hs
  cutData l.group κ h.1 h.2.1 h.2.2 (actual_reference_native_finite_area R l)
    (peripheralCuspClassEquiv R.val l P)

/-- The physical singleton descriptor has stable cusp count and unique
original labels on its planar side at every positively genused reference. -/
theorem actual_original_singleton_planarSide_labels (D : ReferencePants R P g) (hg : 0 < g)
    (a : PSLAxis R.val) (hs : IsSimpleCut R.val (fun _ : Fin 1 => a)) :
    let C := originalSingletonCutData P l a hs
    (∀ S, C.PlanarSide 0 S → 2 ≤ S.card) ∧
      ∀ S T, C.PlanarSide 0 S → C.PlanarSide 0 T → S = T := by
  let κ := prescribedNativeTuple R.val l (fun _ : Fin 1 => a)
  let h := prescribedNativeTuple_simple_disjoint R.val l (fun _ : Fin 1 => a) hs
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hConn := cut_connected l.group κ h.1 h.2.1 h.2.2 hf β
  have hStable := native_marked_vertex_stable l.group κ h.1 h.2.1 h.2.2 hf β
  have hEuler := cut_euler l.group κ h.1 h.2.1 h.2.2 hf β
  change _ = CompleteFiniteType.geometricGenus l.group hf + _ at hEuler
  rw [actual_reference_geometricGenus R l hf P D] at hEuler
  exact ⟨OneEdgeCut.planarSide_labels_card _ hConn hStable,
    OneEdgeCut.planarSide_labels_unique_of_positive_genus _ hConn hg hEuler⟩

end WP.V5.GenuineChildCut
