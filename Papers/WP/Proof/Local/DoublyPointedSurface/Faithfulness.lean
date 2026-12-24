import Papers.WP.Proof.Local.DoublyPointedSurface.MarkedPoints

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry

/-- The second mark is the UNIQUE unit atom; the original physical area
contributes no atom, even when its total area is infinite. -/
theorem marked_measure_singleton (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (q r : OrbitSurface Γ) :
    (area Γ+Measure.dirac q) {r}=(Measure.dirac q) {r} := by
  rw [Measure.add_apply,actual_area_singleton_zero C Γ r,zero_add]

/-- Equality of the EXISTING proper measured classes encodes EXACTLY a full
original-area isometry preserving both ordered marks. The diagonal is allowed.
No new final quotient sigma or isometry field is introduced. -/
theorem markedClass_eq_iff (C : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup)
    (p q : OrbitSurface Γ) (p' q' : OrbitSurface Δ) :
    markedClass C Γ p q=markedClass C Δ p' q' ↔
      (let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
       let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
       ∃ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ,
         e p=p' ∧ e q=q' ∧ MeasurePreserving e (area Γ) (area Δ)) := by
  classical
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
  let _ : T2Space (OrbitSurface Γ) := WP.V5.Local.AreaRootedClasses.quotient_t2_of_geometry Γ (C.geometry Γ)
  let _ : T2Space (OrbitSurface Δ) := WP.V5.Local.AreaRootedClasses.quotient_t2_of_geometry Δ (C.geometry Δ)
  constructor
  · intro h
    obtain ⟨E,hEroot,hEmeasure⟩ :=
      (ProperZero.proper_quotient_relation_bridges
        (markedPointed C Γ p q) (markedPointed C Δ p' q')).1.mp h
    let e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ := E
    have heRoot : e p=p' := hEroot
    have heMeasure : (area Γ+Measure.dirac q).map (e : OrbitSurface Γ → OrbitSurface Δ)=
        area Δ+Measure.dirac q' := hEmeasure
    have hc : @Continuous (OrbitSurface Γ) (OrbitSurface Δ)
        (metricSpaceFromSpecification Γ (C.geometry Γ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (metricSpaceFromSpecification Δ (C.geometry Δ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace e :=
      e.continuous
    have hcOriginal : Continuous (e : OrbitSurface Γ → OrbitSurface Δ) := by
      exact Eq.mp (congrArg₂
        (fun (tΓ : TopologicalSpace (OrbitSurface Γ)) (tΔ : TopologicalSpace (OrbitSurface Δ)) =>
          @Continuous (OrbitSurface Γ) (OrbitSurface Δ) tΓ tΔ (e : OrbitSurface Γ → OrbitSurface Δ))
        (quotient_native_topology Γ (C.geometry Γ)) (quotient_native_topology Δ (C.geometry Δ))) hc
    have hmeas : Measurable (e : OrbitSurface Γ → OrbitSurface Δ) := hcOriginal.measurable
    have hmark : e q=q' := by
      have heval := congrArg (fun μ : Measure (OrbitSurface Δ) => μ {e q}) heMeasure
      rw [Measure.map_apply hmeas (measurableSet_singleton (e q))] at heval
      have hpre : e ⁻¹' ({e q} : Set (OrbitSurface Δ))=({q} : Set (OrbitSurface Γ)) := by
        ext a
        simp only [mem_preimage,mem_singleton_iff]
        exact e.injective.eq_iff
      rw [hpre,marked_measure_singleton C Γ q q,marked_measure_singleton C Δ q' (e q)] at heval
      by_contra hne
      simp [hne,eq_comm] at heval
    have hbase : (area Γ).map e=area Δ := by
      rw [Measure.map_add _ _ hmeas,Measure.map_dirac' hmeas,hmark] at heMeasure
      have hc := congrArg (fun μ : Measure (OrbitSurface Δ) => μ-Measure.dirac q') heMeasure
      simpa only [Measure.add_sub_cancel] using hc
    exact ⟨e,heRoot,hmark,⟨hmeas,hbase⟩⟩
  · rintro ⟨e,heRoot,heMark,he⟩
    have h := (markedClass_isometry C Γ Δ e he p q).symm
    simpa only [heRoot,heMark] using h

end WP.V5.Local.DoubleSurface
