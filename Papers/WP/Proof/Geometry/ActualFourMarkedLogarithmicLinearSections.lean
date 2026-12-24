import Papers.WP.Proof.Geometry.OriginalMarkedLogExtUnitWholeSquare
import Papers.WP.Proof.Geometry.Node.NativeExtLocalizationWholeMaps

/-! The original four-marked conic's log Ext line has actual whole sections
with the specified homogeneous degree-one coefficients. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole
open WP.Geometry.OriginalMarkedLogExt WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing
open scoped BigOperators

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev LogUnit := SheafOfModules.unit (originalFamily K).ringCatSheaf

/-- The coefficient of an actual linear homogeneous form in the indicated
original chart. The scalar map is the common original marked-base map. -/
def markedLogLinearCoefficient (A : Fin 3 → markedBaseRing K) (i : Fin 3) :
    Γ(originalFamily K, familyChart K i) :=
  ∑ k, familyGroundToOpen K (familyChart K i) (A k) *
    familyRatioOn K (familyChart K i) i k le_rfl

private theorem markedLogLinearCoefficient_overlap (A : Fin 3 → markedBaseRing K)
    (i j : Fin 3) :
    cartierRes K (familyOverlap_le_left K i j) (markedLogLinearCoefficient K A i) =
      (familyOverlapUnit K i j).val *
        cartierRes K (familyOverlap_le_right K i j) (markedLogLinearCoefficient K A j) := by
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  let u := familyOverlapUnit K i j
  have hu : u.val = familyRatioOn K V i j hi := by
    have h := nativeRatio_overlap K i j V le_rfl
    rw [cartierRes_self] at h
    exact h
  simp only [markedLogLinearCoefficient, map_sum, map_mul, familyGroundToOpen_restrict,
    nativeRatio_restrict]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change familyGroundToOpen K V (A k) * familyRatioOn K V i k hi =
    u.val * (familyGroundToOpen K V (A k) * familyRatioOn K V j k hj)
  rw [hu, ← familyRatioOn_cocycle K V i j k hi hj]
  ring

/-- Each linear form on the true marked conic gives a whole section of its
original Cartier-dual Ext line. -/
theorem exists_markedLogLinearSection (A : Fin 3 → markedBaseRing K) :
    ∃ s : LogUnit K ⟶ logExt K, ∀ i : Fin 3,
      s.over (familyChart K i) =
        markedLogLinearCoefficient K A i • (logOverFrame K i).inv := by
  let C := originalFamily K
  let L := logExt K
  let T := LogUnit K
  refine exists_globalHom C T L (familyChart K) (familyCharts_cover K)
    (fun i => markedLogLinearCoefficient K A i • (logOverFrame K i).inv) ?_
  intro i j
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  let u := familyOverlapUnit K i j
  let a := restrictedFrame C L (logOverFrame K i) hi
  let b := restrictedFrame C L (logOverFrame K j) hj
  have hFrames : b.inv = u.val • a.inv := by
    have hForward : b.hom = (u⁻¹).val • a.hom := logOverFrame_hom_change K i j
    apply (cancel_epi b.hom).mp
    rw [b.hom_inv_id, hForward, FrameTransport.smul_comp, FrameTransport.comp_smul,
      a.hom_inv_id, smul_smul]
    have hUnits : (u⁻¹).val * u.val = 1 := u.inv_val
    exact ((congrArg (fun r : Γ(C, V) => r • 𝟙 (L.over V)) hUnits).trans
      (one_smul (Γ(C, V)) (𝟙 (L.over V)))).symm
  change restrict C T L hi (markedLogLinearCoefficient K A i • (logOverFrame K i).inv) =
    restrict C T L hj (markedLogLinearCoefficient K A j • (logOverFrame K j).inv)
  rw [restrict_smul, restrict_smul]
  change cartierRes K hi (markedLogLinearCoefficient K A i) • a.inv =
    cartierRes K hj (markedLogLinearCoefficient K A j) • b.inv
  rw [markedLogLinearCoefficient_overlap, hFrames, smul_smul,
    mul_comm (cartierRes K hj (markedLogLinearCoefficient K A j)) u.val]

/-- The coefficients of the whole section read back in the actual native
affine chart through the original scheme and global-section isomorphisms. -/
theorem markedLogLinearCoefficient_native (A : Fin 3 → markedBaseRing K) (i : Fin 3) :
    (Scheme.ΓSpecIso (nativeRing K i)).hom
      ((nativeSectionsIso K i).hom (markedLogLinearCoefficient K A i)) =
      ∑ k, nativeGroundMap K i (A k) * nativeRatioValues K i k := by
  simp only [markedLogLinearCoefficient, map_sum, map_mul, nativeGround_sections,
    nativeRatioSections]
  apply Finset.sum_congr rfl
  intro k _
  let e := Scheme.ΓSpecIso (nativeRing K i)
  have h (r : nativeRing K i) : e.hom (e.inv r) = r :=
    ConcreteCategory.congr_hom e.inv_hom_id r
  change e.hom (e.inv (nativeGroundMap K i (A k))) *
    e.hom (e.inv (nativeRatioValues K i k)) = _
  rw [h, h]

end WP.Geometry.GlobalConormal
