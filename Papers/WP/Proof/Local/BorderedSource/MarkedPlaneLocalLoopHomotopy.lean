import Papers.WP.Proof.Local.BorderedSource.ReferencePlanePunctures
import Papers.WP.Proof.Topology.Clutching.PunctureAlexanderHomotopy

/-! A supported plane marking fixes the orientation of each true cusp
word. The local version clips the actual one-puncture homotopy into
a disk that contains no other original label. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.ComplexPhaseHomotopy (PuncturedComplex)
open WP.Topology.PunctureAlexander
open WP.Topology.SimpleLoopPrimitive (mapLoop mapLoop_eq_of_pointwise)
open WP.Topology.FreePuncturedWinding (mapLoop_freelyHomotopic)

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last k))
local notation "T" => {p : Q // p ≠ root}
local notation "marks" => fun (D : T ≃ₜ ℂ) (j : Fin k) => D (labelInPlane P l j)
local notation "coord" => fun (D : T ≃ₜ ℂ) (x : Old) => D (oldInPlane P l x)

/-- A genuine supported marking on the original punctured plane sends a
loop in an isolated cusp disk to the same oriented free class whenever
its image is in that same disk. The homotopy never visits another mark. -/
theorem actual_marked_plane_local_loop_freelyHomotopic
    (D : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ) (hA : ∀ j, A (marks D j) = marks D j)
    (K : Set ℂ) (hK : IsCompact K) (hId : EqOn A id Kᶜ)
    (i : Fin k) (V : ℂ ≃ₜ ℂ) (hV : V (marks D i) = 0)
    (hMarks : ∀ j ≠ i, 1 < ‖V (marks D j)‖)
    (f : ClosedLoop Old)
    (hF : ∀ t, ‖V (coord D (f.map t))‖ ≤ 1)
    (hG : ∀ t, ‖V (A (coord D (f.map t)))‖ ≤ 1) :
    let H := marked_plane_old_homeomorph P l D A hA
    f.FreelyHomotopic (mapLoop ⟨H,H.continuous⟩ f) := by
  dsimp only
  let H := marked_plane_old_homeomorph P l D A hA
  let g := mapLoop (⟨H,H.continuous⟩ : C(Old,Old)) f
  let E := actual_reference_punctured_plane P l D
  let A' := V.symm.trans (A.trans V)
  have hInv : V.symm 0 = marks D i := by rw [←hV,V.symm_apply_apply]
  have hA₀ : A' 0 = 0 := by
    change V (A (V.symm 0)) = 0
    rw [hInv,hA,hV]
  have hK' : IsCompact (V '' K) := hK.image V.continuous
  have hId' : EqOn A' id (V '' K)ᶜ := by
    intro z hz
    have hz' : V.symm z ∉ K := fun he => hz ⟨_,he,V.apply_symm_apply _⟩
    change V (A (V.symm z)) = z
    rw [hId hz',id_eq,V.apply_symm_apply]
  let q (x : Old) : ℂ := V (coord D x)
  have hq : Continuous q := V.continuous.comp (D.continuous.comp (continuous_oldInPlane P l))
  have hqNZ (x : Old) : q x ≠ 0 := by
    intro he
    have hEq : (E x).val = marks D i := V.injective (he.trans hV.symm)
    exact (E x).property ⟨i,hEq.symm⟩
  let lift (u : ClosedLoop Old) (hu : ∀ t, ‖q (u.map t)‖ ≤ 1) : ClosedLoop PuncturedUnitDisk := {
    map := ⟨fun t => ⟨q (u.map t),hu t,hqNZ (u.map t)⟩,
      (hq.comp u.map.continuous).subtype_mk (fun t => ⟨hu t,hqNZ (u.map t)⟩)⟩
    closed := Subtype.ext (congrArg q u.closed) }
  have hRead (t : unitInterval) : q (g.map t) = A' (q (f.map t)) := by
    change V (coord D (H (f.map t))) = V (A (V.symm (V (coord D (f.map t)))))
    rw [V.symm_apply_apply]
    exact congrArg V (marked_plane_old_homeomorph_read P l D A hA (f.map t))
  have hg (t : unitInterval) : ‖q (g.map t)‖ ≤ 1 := by
    rw [hRead t]
    change ‖V (A (V.symm (V (coord D (f.map t)))))‖ ≤ 1
    rw [V.symm_apply_apply]
    exact hG t
  let fD := lift f hF
  let gD := lift g hg
  let J : C(PuncturedUnitDisk,PuncturedComplex) :=
    ⟨fun z => ⟨z.val,z.property.2⟩,continuous_subtype_val.subtype_mk (fun z => z.property.2)⟩
  obtain ⟨gP,hgP,hHom⟩ := compact_support_puncture_free_homotopy A' hA₀ (V '' K) hK' hId' (mapLoop J fD)
  have hPlane : mapLoop J gD = gP := by
    apply mapLoop_eq_of_pointwise
    intro t
    apply Subtype.ext
    change q (g.map t) = (gP.map t).val
    exact (hRead t).trans (hgP t).symm
  have hDisk : fD.FreelyHomotopic gD :=
    punctured_unit_disk_free_homotopy_of_plane fD gD (hPlane.symm ▸ hHom)
  have hBack (z : PuncturedUnitDisk) : V.symm z.val ∉ range (marks D) := by
    rintro ⟨j,hj⟩
    have hEq : V (marks D j) = z.val := by rw [hj,V.apply_symm_apply]
    by_cases hj' : j = i
    · rw [hj',hV] at hEq
      exact z.property.2 hEq.symm
    · exact (not_lt_of_ge z.property.1) (hEq ▸ hMarks j hj')
  let B : C(PuncturedUnitDisk,Old) := ⟨fun z => E.symm ⟨V.symm z.val,hBack z⟩,
    E.symm.continuous.comp ((V.symm.continuous.comp continuous_subtype_val).subtype_mk hBack)⟩
  have hLift (u : ClosedLoop Old) (hu : ∀ t, ‖q (u.map t)‖ ≤ 1) :
      mapLoop B (lift u hu) = u := by
    apply mapLoop_eq_of_pointwise
    intro t
    apply E.injective
    change E (E.symm ⟨V.symm (V (coord D (u.map t))),_⟩) = E (u.map t)
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact V.symm_apply_apply _
  have hh := mapLoop_freelyHomotopic B hDisk
  rw [hLift f hF,hLift g hg] at hh
  exact hh

end WP.V5.Local.BorderedSource
