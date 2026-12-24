import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.BorderedSource.ReferenceJordanChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffLift
import Papers.WP.Proof.Topology.PlanarMarkedJordanChange
import Papers.WP.Proof.Topology.RelativeJordanFilledTransport

/-! On the actual relative reference plane, a marked change of circle
induces one orientation-compatible peripheral relabelling carrying the
same original primitive cutting deck word. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.Topology.PlanarMarkedJordanChange
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive (circleDomain circleDomain_mk)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => FilledPoint l.group
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "root" => newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "mark[" D ";" i "]" => D (labelInPlane P l i)
local notation "z[" D ";" y "]" => D (oldInPlane P l y)

private theorem reference_plane_label_injective (D : T ≃ₜ ℂ) :
    Injective (fun i : Fin n => mark[D;i]) := by
  intro i j he
  have h := congrArg Subtype.val (D.injective he)
  change Sum.inr (peripheralCuspClass R.val l P i.castSucc) =
    Sum.inr (peripheralCuspClass R.val l P j.castSucc) at h
  exact Fin.castSucc_injective n ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj h))

/-- A compactly supported permutation of actual finite marks with the
omitted mark fixed lifts to the same oriented relative reference action. -/
theorem original_peripheral_relabelling_of_compact_plane_support
    (D : T ≃ₜ ℂ) (H : ℂ ≃ₜ ℂ) (K : Set ℂ)
    (hK : IsCompact K) (hFix : EqOn H id Kᶜ)
    (σ₀ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n+1)))
    (hLast : σ (Fin.last n) = Fin.last n)
    (hFinite : ∀ i, σ i.castSucc = (σ₀ i).castSucc)
    (hMarks : ∀ i, H mark[D;i] = mark[D;σ₀ i]) :
    ∃ r : PeripheralRelabelling P σ, ∀ z, z[D;π (r.lift z)] = H z[D;π z] := by
  obtain ⟨F,hRoot,hLift⟩ := WP.Topology.exists_homeomorph_extending_compactly_supported_punctured_chart
    root D H K hK hFix
  have hCenters : ∀ i, F (newPoint l.group (peripheralCuspClass R.val l P i)) =
      newPoint l.group (peripheralCuspClass R.val l P (σ i)) := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · rw [hLast]
      exact hRoot
    · have h := hLift (labelInPlane P l i)
      change F (newPoint l.group (peripheralCuspClass R.val l P i.castSucc)) =
        (D.symm (H mark[D;i])).val at h
      rw [hMarks,D.symm_apply_apply] at h
      rw [hFinite]
      exact h
  let marks := range (fun i : Fin n => mark[D;i])
  have hPerm (p : ℂ) : p ∈ marks ↔ H p ∈ marks := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ₀ i,(hMarks i).symm⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := σ₀.surjective j
      exact ⟨i,H.injective ((hMarks i).trans hj)⟩
  let E := actual_reference_punctured_plane P l D
  let J : (marksᶜ : Set ℂ) ≃ₜ (marksᶜ : Set ℂ) := H.subtype fun p => not_congr (hPerm p)
  let h : Old ≃ₜ Old := (E.trans J).trans E.symm
  have hVal (y : Old) : z[D;h y] = H z[D;y] := by
    exact congrArg Subtype.val (E.apply_symm_apply (J (E y)))
  have hOld (y : Old) : F (oldPoint l.group y) = oldPoint l.group (h y) := by
    change F (oldInPlane P l y).val = (oldInPlane P l (h y)).val
    rw [hLift (oldInPlane P l y),← hVal,D.symm_apply_apply]
  let B := K ∪ marks
  have hB : IsCompact B := hK.union (finite_range _).isCompact
  obtain ⟨M,hM⟩ := (hB.image continuous_norm).bddAbove
  let w : ℂ := ((|M|+1 : ℝ) : ℂ)
  have hw : w ∉ B := by
    intro h
    have h' := hM (mem_image_of_mem _ h)
    change ‖((|M|+1 : ℝ) : ℂ)‖ ≤ M at h'
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h'
    linarith only [h',le_abs_self M]
  let y := E.symm ⟨w,fun h => hw (Or.inr h)⟩
  obtain ⟨x,hx⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group y
  have hYK : z[D;y] ∈ Kᶜ := by
    change (E y).val ∉ K
    rw [show E y = ⟨w,fun h => hw (Or.inr h)⟩ from E.apply_symm_apply _]
    exact fun h => hw (Or.inl h)
  have hNear : ∀ᶠ a in 𝓝 (π x), h a = a := by
    rw [hx]
    have hC : Continuous (fun a : Old => z[D;a]) := D.continuous.comp (continuous_oldInPlane P l)
    filter_upwards [(hK.isClosed.isOpen_compl.preimage hC).mem_nhds hYK] with a ha
    apply E.injective
    apply Subtype.ext
    exact (hVal a).trans (hFix ha)
  obtain ⟨r,hR⟩ := peripheralRelabelling_of_filled_homeomorph P l σ F h x hNear hOld hCenters
  exact ⟨r,fun z => (congrArg (fun y : Old => z[D;y]) (hR z)).trans (hVal (π z))⟩

/-- A prescribed permutation matching the marked disk partitions
also carries the actual old physical cuff to the new physical cuff
in the oriented reference marking. -/
theorem original_relative_cuff_relabelling_of_marked_partitions
    (D : T ≃ₜ ℂ) (a b : PSLAxis R.val)
    (σ₀ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n+1)))
    (hLast : σ (Fin.last n) = Fin.last n)
    (hFinite : ∀ i, σ i.castSucc = (σ₀ i).castSucc)
    (A : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D a))
    (B : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D b))
    (hSide : ∀ i, mark[D;i] ∈ interior (range A.map) ↔ mark[D;σ₀ i] ∈ interior (range B.map)) :
    ∃ (r : PeripheralRelabelling P σ) (d : Deck R.val) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ r.deck a.deck = d * b.deck^s * d⁻¹ ∧
      r.lift '' axisWall a = (fun z : ℍ => (d : PSL2) • z) '' axisWall b := by
  let E := liftHomeomorph R.val l
  let f := referenceAxisPlaneLoop P l E D a
  let g := referenceAxisPlaneLoop P l E D b
  have hMarks (c : PSLAxis R.val) (i : Fin n) : mark[D;i] ∉ (referenceAxisPlaneLoop P l E D c).trace := by
    rintro ⟨t,ht⟩
    have he : mark[D;i] ∈ range (fun y : Old => z[D;y]) :=
      ⟨E.symm (projection R.val (c.axis (t.val*c.period))),ht⟩
    rw [reference_old_plane_range P l D] at he
    exact he (mem_range_self i)
  let p (i : Fin n) := mark[D;i]
  obtain ⟨H,ρ,K,hK,hId,hMark,hCurves⟩ := exists_relative_jordan_change_matching_marks A B p (p ∘ σ₀)
    (reference_plane_label_injective P l D) ((reference_plane_label_injective P l D).comp σ₀.injective)
    (hMarks a) (fun i => hMarks b (σ₀ i)) hSide
  obtain ⟨r,hR⟩ := original_peripheral_relabelling_of_compact_plane_support P l D H K hK hId
    σ₀ σ hLast hFinite hMark
  let C := circleDomain.symm.trans (ρ.trans circleDomain)
  have hMatch (t : unitInterval) (u : ℝ) (hu : C (circleParam t.val) = circleParam u) :
      projection R.val (r.lift (a.axis (t.val*a.period))) = projection R.val (b.axis (u*b.period)) := by
    let w : unitInterval :=
      ⟨toIcoMod one_pos 0 u,(toIcoMod_mem_Ico' one_pos u).1,(toIcoMod_mem_Ico' one_pos u).2.le⟩
    have hCircle : circleParam w.val = circleParam u :=
      (show Function.Periodic circleParam 1 from fun z => by
        change AddCircle.toCircle ((z+1 : ℝ) : AddCircle (1:ℝ)) = AddCircle.toCircle (z : AddCircle (1:ℝ))
        rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]).sub_zsmul_eq (toIcoDiv one_pos 0 u)
    have hρ : ρ (Quot.mk loopCircleEndpoint t) = Quot.mk loopCircleEndpoint w := by
      apply circleDomain.injective
      have he : C (circleParam t.val) = circleDomain (ρ (Quot.mk loopCircleEndpoint t)) := by
        rw [← circleDomain_mk]
        change circleDomain (ρ (circleDomain.symm (circleDomain (Quot.mk loopCircleEndpoint t)))) = _
        rw [circleDomain.symm_apply_apply]
      rw [← he,hu,circleDomain_mk,hCircle]
    have hTrace := hCurves (Quot.mk loopCircleEndpoint t)
    rw [hρ] at hTrace
    change H (f.map t) = g.map w at hTrace
    have hF : f.map t = z[D;π (a.axis (t.val*a.period))] := by
      change z[D;E.symm (projection R.val (a.axis (t.val*a.period)))] = _
      exact congrArg (fun y : Old => z[D;y]) (E.symm_apply_apply (π (a.axis (t.val*a.period))))
    have hG : g.map w = z[D;π (b.axis (w.val*b.period))] := by
      change z[D;E.symm (projection R.val (b.axis (w.val*b.period)))] = _
      exact congrArg (fun y : Old => z[D;y]) (E.symm_apply_apply (π (b.axis (w.val*b.period))))
    rw [hF,hG,← hR] at hTrace
    have hwP : Function.Periodic (fun v : ℝ => projection R.val (b.axis (v*b.period))) 1 := by
      intro v
      change projection R.val (b.axis ((v+1)*b.period)) = projection R.val (b.axis (v*b.period))
      rw [show (v+1)*b.period = v*b.period+b.period by ring,← b.translates]
      exact projection_smul R.val b.deck _
    have hwAxis : projection R.val (b.axis (w.val*b.period)) = projection R.val (b.axis (u*b.period)) :=
      hwP.sub_zsmul_eq (toIcoDiv one_pos 0 u)
    exact (congrArg E ((oldPoint_isOpenEmbedding l.group).injective (congrArg Subtype.val
      (D.injective hTrace)))).trans hwAxis
  exact ⟨r,original_reference_cuff_wall_transport R.val l a b r.lift r.deck
    r.lift_equivariant C hMatch⟩

#print axioms original_peripheral_relabelling_of_compact_plane_support
#print axioms original_relative_cuff_relabelling_of_marked_partitions

end WP.V5.BoundaryRelabelProposal
