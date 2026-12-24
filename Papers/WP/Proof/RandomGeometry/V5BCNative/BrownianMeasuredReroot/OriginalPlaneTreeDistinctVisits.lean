import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDyckContour
import Mathlib.Data.List.Nodup

/-! Each actual plane edge has a unique address and exactly two
oppositely oriented visits in the ordered contour. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

/-- The child endpoint identifies the original edge. -/
def PlaneContourVisit.edgeAddress (e : PlaneContourVisit) : PlaneAddress :=
  match e.step with
  | U => e.target
  | D => e.source

theorem PlaneContourVisit.edgeAddress_mapAddress (f : PlaneAddress → PlaneAddress)
    (e : PlaneContourVisit) : (e.mapAddress f).edgeAddress = f e.edgeAddress := by
  cases e with
  | mk s t dir => cases dir <;> rfl

private theorem nextSiblingAddress_injective : Function.Injective nextSiblingAddress := by
  intro p q h
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons j u => simp [nextSiblingAddress] at h
  | cons i t =>
    cases q with
    | nil => simp [nextSiblingAddress] at h
    | cons j u => simpa [nextSiblingAddress] using h

private theorem mapAddress_injective {f : PlaneAddress → PlaneAddress}
    (hf : Function.Injective f) : Function.Injective (PlaneContourVisit.mapAddress f) := by
  rintro ⟨a,b,s⟩ ⟨a',b',s'⟩ h
  obtain ⟨ha,hb,hs⟩ := PlaneContourVisit.mk.inj h
  obtain rfl : a = a' := hf ha
  obtain rfl : b = b' := hf hb
  obtain rfl : s = s' := hs
  rfl

/-- The root has no incoming tree edge, so every edge address is nonempty. -/
theorem planeContour_edgeAddress_ne_nil (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) : e.edgeAddress ≠ [] := by
  induction f generalizing e with
  | nil => simp [planeContour] at he
  | node _ child siblings ihChild ihSiblings =>
    simp only [planeContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at he
    rcases he with ((rfl | ⟨d,hd,rfl⟩) | rfl) | ⟨d,hd,rfl⟩
    · simp [PlaneContourVisit.edgeAddress]
    · simp [PlaneContourVisit.edgeAddress_mapAddress]
    · simp [PlaneContourVisit.edgeAddress]
    · rw [PlaneContourVisit.edgeAddress_mapAddress]
      intro h
      exact ihSiblings d hd (nextSiblingAddress_injective h)

/-- Each directed visit to an original tree edge has one actual contour rank. -/
theorem planeContour_nodup (f : PlaneForest) : (planeContour f).Nodup := by
  induction f with
  | nil => exact List.nodup_nil
  | node _ child siblings ihChild ihSiblings =>
    let up : PlaneContourVisit := ⟨[],[0],U⟩
    let down : PlaneContourVisit := ⟨[0],[],D⟩
    let L := (planeContour child).map (PlaneContourVisit.mapAddress (0 :: ·))
    let R := (planeContour siblings).map (PlaneContourVisit.mapAddress nextSiblingAddress)
    have hL : L.Nodup := ihChild.map (mapAddress_injective (fun _ _ h => (List.cons.inj h).2))
    have hR : R.Nodup := ihSiblings.map (mapAddress_injective nextSiblingAddress_injective)
    have hLowner (e : PlaneContourVisit) (he : e ∈ L) :
        ∃ p : PlaneAddress, p ≠ [] ∧ e.edgeAddress = 0 :: p := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      exact ⟨d.edgeAddress,planeContour_edgeAddress_ne_nil child d hd,
        PlaneContourVisit.edgeAddress_mapAddress _ _⟩
    have hRowner (e : PlaneContourVisit) (he : e ∈ R) :
        ∃ (j : ℕ) (p : PlaneAddress), e.edgeAddress = (j + 1) :: p := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      have hNe := planeContour_edgeAddress_ne_nil siblings d hd
      rw [PlaneContourVisit.edgeAddress_mapAddress]
      cases h : d.edgeAddress with
      | nil => exact (hNe h).elim
      | cons j p => exact ⟨j,p,rfl⟩
    have hSingleL (e : PlaneContourVisit) (he : e.edgeAddress = [0]) : e ∉ L := by
      intro h
      obtain ⟨p,hp,he'⟩ := hLowner e h
      rw [he] at he'
      exact hp (List.cons.inj he').2.symm
    have hSingleR (e : PlaneContourVisit) (he : e.edgeAddress = [0]) : e ∉ R := by
      intro h
      obtain ⟨j,p,he'⟩ := hRowner e h
      rw [he] at he'
      have hj := (List.cons.inj he').1
      omega
    have hUp : up.edgeAddress = [0] := rfl
    have hDown : down.edgeAddress = [0] := rfl
    have hNe : up ≠ down := by decide
    change ([up] ++ L ++ [down] ++ R).Nodup
    rw [List.append_assoc,List.append_assoc]
    change (up :: (L ++ down :: R)).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · simp [List.mem_append,hSingleL up hUp,hSingleR up hUp,hNe]
    · apply List.nodup_append'.mpr
      refine ⟨hL,List.nodup_cons.mpr ⟨hSingleR down hDown,hR⟩,?_⟩
      intro e heL heOther
      rcases List.mem_cons.mp heOther with rfl | heR
      · exact hSingleL down hDown heL
      · obtain ⟨p,_,hl⟩ := hLowner e heL
        obtain ⟨j,q,hr⟩ := hRowner e heR
        have h := (List.cons.inj (hl.symm.trans hr)).1
        omega

/-- The literal rank map is injective on unlabelled visits. -/
theorem planeContour_get_injective (f : PlaneForest) :
    Function.Injective (planeContour f).get :=
  (planeContour_nodup f).injective_get

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
