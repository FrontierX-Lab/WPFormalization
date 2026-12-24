import Papers.WP.Proof.Topology.RetainedPantsChart.CollarFibers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.PartialMatchingClassification
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive

abbrev UnitCircle := Metric.sphere (0 : ℂ) 1
private abbrev valid : 1 ≤ 0 ∨ 1 ≤ 3 := Or.inr (by decide)

private theorem circleParam_normalized (t : I) :
    circleParam (normalizeEndpoint t).val = circleParam t.val := by
  by_cases ht : t = 1
  · subst t
    simpa [normalizeEndpoint] using circleParam_closes
  · simp [normalizeEndpoint, ht]

private theorem circleParam_endpointFiber (s t : I) :
    circleParam s.val = circleParam t.val ↔ EndpointFiber s t := by
  constructor
  · intro he
    have hn : normalizeEndpoint s = normalizeEndpoint t := Subtype.ext <|
      circleParam_injOn ⟨(normalizeEndpoint s).property.1, (normalizeEndpoint_mem s).2⟩
        ⟨(normalizeEndpoint t).property.1, (normalizeEndpoint_mem t).2⟩ (by
          rwa [circleParam_normalized, circleParam_normalized])
    by_cases hs : s = 1 <;> by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have ht0 : t = 0 := by simpa [normalizeEndpoint, hs, ht] using hn.symm
      exact Or.inr (Or.inr ⟨hs,ht0⟩)
    · have hs0 : s = 0 := by simpa [normalizeEndpoint, hs, ht] using hn
      exact Or.inr (Or.inl ⟨hs0,ht⟩)
    · exact Or.inl (by simpa [normalizeEndpoint, hs, ht] using hn)
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · change circleParam 0 = circleParam 1
      exact circleParam_closes
    · change circleParam 1 = circleParam 0
      exact circleParam_closes.symm

private theorem exists_circleParam (z : UnitCircle) : ∃ s : I, circleParam s.val = z := by
  obtain ⟨s, hs, he⟩ := circleParam_surjOn (mem_univ z)
  exact ⟨⟨s,hs⟩,he⟩

/-- The cylinder map induced by the genuine angular parameter on the stock quotient. -/
def collarCylinder (j : Fin 3) (p : UnitCircle × I) : StockPants :=
  collarPoint j ((exists_circleParam p.1).choose) p.2

@[simp] theorem collarCylinder_circleParam (j : Fin 3) (s d : I) :
    collarCylinder j (circleParam s.val, d) = collarPoint j s d := by
  let z := circleParam s.val
  have hφ := (exists_circleParam z).choose_spec
  apply (collarPoint_eq_iff j _ _ _ _).mpr
  exact ⟨rfl, (circleParam_endpointFiber _ _).mp hφ⟩

private def cylinderParam (q : I × I) : UnitCircle × I := (circleParam q.1.val,q.2)

private theorem cylinderParam_quotient : IsQuotientMap cylinderParam := by
  have h₁ : Continuous (fun q : I × I => circleParam q.1.val) :=
    continuous_circleParam.comp (continuous_subtype_val.comp continuous_fst)
  have hC : Continuous cylinderParam := h₁.prodMk continuous_snd
  have hS : Surjective cylinderParam := by
    rintro ⟨z,d⟩
    obtain ⟨s,hs⟩ := exists_circleParam z
    exact ⟨(s,d), Prod.ext hs rfl⟩
  exact hC.isClosedMap.isQuotientMap hC hS

theorem continuous_collarCylinder (j : Fin 3) : Continuous (collarCylinder j) := by
  apply cylinderParam_quotient.continuous_iff.mpr
  have he : collarCylinder j ∘ cylinderParam = (fun p : I × I => collarPoint j p.1 p.2) :=
    funext (fun p => collarCylinder_circleParam j p.1 p.2)
  rw [he]
  exact continuous_collarPoint j

theorem collarCylinder_injective (j : Fin 3) : Injective (collarCylinder j) := by
  rintro ⟨x,d⟩ ⟨y,e⟩ h
  obtain ⟨s,hs⟩ := exists_circleParam x
  obtain ⟨t,ht⟩ := exists_circleParam y
  rw [← hs, ← ht] at h
  rw [collarCylinder_circleParam, collarCylinder_circleParam] at h
  obtain ⟨hde,hst⟩ := (collarPoint_eq_iff j s d t e).mp h
  exact Prod.ext (hs.symm.trans (((circleParam_endpointFiber s t).mpr hst).trans ht)) hde

/-- The collar with a strict depth bound, including the original free boundary. -/
def openCollar (j : Fin 3) (δ : ℝ) : Set StockPants :=
  {x | ∃ s : UnitCircle, ∃ d : I, d.val < δ ∧ collarCylinder j (s,d) = x}

/-- The whole compact collar up to the specified transverse depth. -/
def closedCollar (j : Fin 3) (δ : ℝ) : Set StockPants :=
  {x | ∃ s : UnitCircle, ∃ d : I, d.val ≤ δ ∧ collarCylinder j (s,d) = x}

theorem closedCollar_compact (j : Fin 3) (δ : ℝ) : IsCompact (closedCollar j δ) := by
  let B : Set (UnitCircle × I) := {p | p.2.val ≤ δ}
  have hB : IsClosed B := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have he : closedCollar j δ = collarCylinder j '' B := by
    ext x
    simp only [closedCollar, Set.mem_setOf_eq, Set.mem_image, B, Prod.exists]
  rw [he]
  exact hB.isCompact.image (continuous_collarCylinder j)

theorem isOpen_openCollar (j : Fin 3) (δ : ℝ) (hδ : δ ≤ 1) : IsOpen (openCollar j δ) := by
  let F (p : I × I) : StockPants := Quot.mk (OrientableRel 0 3) (diskPolar p.1 p.2)
  have hP : IsQuotientMap (fun p : I × I => diskPolar p.1 p.2) :=
    continuous_diskPolar.isClosedMap.isQuotientMap continuous_diskPolar diskPolar_surjective
  have hF : IsQuotientMap F := isQuotientMap_quot_mk.comp hP
  have hPre : F ⁻¹' openCollar j δ = {p : I × I | rawCollarHeight j p.1 p.2 < δ} := by
    ext p
    rcases p with ⟨t,r⟩
    change (∃ s : UnitCircle, ∃ d : I,
      d.val < δ ∧ collarCylinder j (s,d) = Quot.mk (OrientableRel 0 3) (diskPolar t r)) ↔
        rawCollarHeight j t r < δ
    constructor
    · rintro ⟨s,d,hd,hq⟩
      obtain ⟨s',hs'⟩ := exists_circleParam s
      rw [← hs', collarCylinder_circleParam] at hq
      obtain ⟨u,_,hu⟩ := collarPoint_raw_fiber j s' d _ hq
      have hcoords := diskPolar_eq_coords (collarAngle_pos j u d) (collarAngle_lt_one j u d)
        (collarRadius_pos u d) hu.symm
      rw [← hcoords.1,← hcoords.2,rawCollarHeight_collar]
      exact hd
    · intro h
      obtain ⟨s,d,hs,hr,hd⟩ := exists_collar_coords j t r (h.le.trans hδ)
      refine ⟨circleParam s.val,d,by rwa [hd],?_⟩
      rw [collarCylinder_circleParam,collarPoint,collarRawPoint,hs,hr]
  apply hF.isOpen_preimage.mp
  rw [hPre]
  exact isOpen_lt (continuous_rawCollarHeight j) continuous_const

theorem collarCylinder_at_zero (j : Fin 3) :
    Set.range (fun s : UnitCircle => collarCylinder j (s,0)) = freeCircleSet 0 3 j := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨s',rfl⟩ := exists_circleParam s
    exact ⟨s',((collarCylinder_circleParam j s' 0).trans (collarPoint_depth_zero j s')).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨circleParam t.val,(collarCylinder_circleParam j t 0).trans (collarPoint_depth_zero j t)⟩

theorem collarCylinder_mem_freeSideSet_iff (j : Fin 3) (s : UnitCircle) (d : I) :
    collarCylinder j (s,d) ∈ freeSideSet 0 3 ↔ d = 0 := by
  obtain ⟨t,rfl⟩ := exists_circleParam s
  rw [collarCylinder_circleParam,collarPoint_mem_freeSideSet_iff]

end WP.Topology.RetainedPantsChart
